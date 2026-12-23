import Canon.GroupTheory.Splitting
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.Vertices
import Canon.Lemmas.GroupTheory.Splitting
import Canon.Lemmas.GroupTheory.TreeAction.Hyperbolic

/-!
# Groups that fix a vertex of every tree with free edges

By the theory of Bass and Serre a group fixes a vertex of each tree on whose edges it acts freely,
`LowDimensionalTopology.FixesVertexInTrees`, exactly when it does not split over the trivial subgroup in the
official sense: it is neither the free product of two nontrivial groups nor infinite cyclic.

## Main results

* `Published3.Links.FixedVertices.fixesVertexInTrees_iff`
-/

open Monoid TreeAction TreeSpelling

universe u

namespace Published3.Links.FixedVertices

variable {G : Type u} [Group G]

/-- The amalgam of two subgroups that meet in the trivial group is their free product. -/
theorem bijective_amalgamHom_iff {K : Bool → Subgroup G} (h : ⨅ i, K i = ⊥) :
    Function.Bijective (Group.amalgamHom K) ↔
      Function.Bijective (Coprod.lift (K true).subtype (K false).subtype) := by
  have h1 (x : ↥(⨅ i, K i)) : x = 1 := Subtype.ext ((Subgroup.mem_bot).1 (h ▸ x.2))
  let φ (i : Bool) : ↥(⨅ i, K i) →* K i := Subgroup.inclusion (iInf_le K i)
  let f : Coprod (K true) (K false) →* PushoutI φ :=
    Coprod.lift (PushoutI.of (φ := φ) true) (PushoutI.of (φ := φ) false)
  let g : PushoutI φ →* Coprod (K true) (K false) :=
    PushoutI.lift (fun i => match i with
      | true => Coprod.inl
      | false => Coprod.inr) 1 (by
        rintro (_ | _) <;> ext x <;> rw [h1 x] <;> simp)
  have hgf : g.comp f = MonoidHom.id _ := by
    ext x <;> simp [f, g]
  have hfg : f.comp g = MonoidHom.id _ := by
    refine PushoutI.hom_ext (fun i => ?_) ?_
    · cases i <;> ext x <;> simp [f, g]
    · ext x
      rw [h1 x, map_one, map_one]
  have hf : Function.Bijective f :=
    ⟨Function.LeftInverse.injective (DFunLike.congr_fun hgf),
      Function.RightInverse.surjective (DFunLike.congr_fun hfg)⟩
  have key : (Group.amalgamHom K).comp f = Coprod.lift (K true).subtype (K false).subtype := by
    ext x
    · exact PushoutI.lift_subtype_of K true x
    · simp only [MonoidHom.comp_apply, f, Coprod.lift_apply_inr]
      exact PushoutI.lift_subtype_of K false x
  rw [← key, MonoidHom.coe_comp]
  exact (Function.Bijective.of_comp_iff _ hf).symm

/-- An HNN extension with trivial associated subgroups is the free product of its base and an
infinite cyclic group. -/
theorem exists_bijective_coprod_freeGroup {H : Type u} [Group H] {A B : Subgroup H} (φ : A ≃* B)
    (hA : A = ⊥) : ∃ f : HNNExtension H A B φ →* Coprod H (FreeGroup PUnit.{u + 1}),
      Function.Bijective f := by
  have h1 (a : A) : a = 1 := Subtype.ext ((Subgroup.mem_bot).1 (hA ▸ a.2))
  let g : Coprod H (FreeGroup PUnit.{u + 1}) →* HNNExtension H A B φ :=
    Coprod.lift HNNExtension.of (FreeGroup.lift fun _ => HNNExtension.t)
  let f : HNNExtension H A B φ →* Coprod H (FreeGroup PUnit.{u + 1}) :=
    HNNExtension.lift Coprod.inl (Coprod.inr (FreeGroup.of ⟨⟩)) fun a => by
      rw [h1 a, map_one]
      simp
  have hgf : g.comp f = MonoidHom.id _ := by
    ext x <;> simp [f, g]
  have hfg : f.comp g = MonoidHom.id _ := by
    ext x <;> simp [f, g]
  exact ⟨f, Function.LeftInverse.injective (DFunLike.congr_fun hgf),
    Function.RightInverse.surjective (DFunLike.congr_fun hfg)⟩

/-- A free product of two proper subgroups fixes no vertex of its tree. -/
theorem not_fixesVertexInTrees_of_coprod {A B : Subgroup G} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (h : Function.Bijective (Coprod.lift A.subtype B.subtype)) :
    ¬ LowDimensionalTopology.FixesVertexInTrees G := fun hG => by
  let e := MulEquiv.ofBijective _ h
  have : Nonempty (CoprodTree.Vertex A B) := ⟨.inl (QuotientGroup.mk 1)⟩
  let := MulAction.compHom (CoprodTree.Vertex A B) e.symm.toMonoidHom
  obtain ⟨v, hv⟩ := hG _ _ ((CoprodTree.tree A B).isFreeOnEdges_graph.comap e.symm.toMonoidHom
    e.symm.injective)
  have hv' (c : Coprod A B) : c • v = v :=
    (congrArg (· • v) (e.symm_apply_apply c).symm).trans (hv (e c))
  rcases v with v | v <;> obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  · refine hA (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (Sum.inl.inj (hv' (g * (e.symm x)⁻¹ * g⁻¹)))
    have ha' : Coprod.inl a = e.symm x := ha.trans (by simp [mul_assoc])
    have hx : (a : G) = x := by simpa [e] using (MulEquiv.eq_symm_apply e).1 ha'
    exact hx ▸ a.2
  · refine hB (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (Sum.inr.inj (hv' (g * (e.symm x)⁻¹ * g⁻¹)))
    have ha' : Coprod.inr a = e.symm x := ha.trans (by simp [mul_assoc])
    have hx : (a : G) = x := by simpa [e] using (MulEquiv.eq_symm_apply e).1 ha'
    exact hx ▸ a.2

/-- An HNN extension over the trivial group fixes no vertex of its tree. -/
theorem not_fixesVertexInTrees_of_hnnExtension {H : Subgroup G} {A B : Subgroup H} {φ : A ≃* B}
    {t : G} {ht : ∀ a : A, t * H.subtype (a : H) = H.subtype (φ a : H) * t} (hA : A = ⊥)
    (h : Function.Bijective (HNNExtension.lift H.subtype t ht)) :
    ¬ LowDimensionalTopology.FixesVertexInTrees G := fun hG => by
  let e := MulEquiv.ofBijective _ h
  obtain ⟨f, hf⟩ := exists_bijective_coprod_freeGroup φ hA
  obtain ⟨g, hg⟩ := exists_conj_mem_range_inl hG (f.comp e.symm.toMonoidHom)
    (hf.1.comp e.symm.injective)
  obtain ⟨y, hy⟩ := hf.2 (g * Coprod.inr (FreeGroup.of PUnit.unit) * g⁻¹)
  obtain ⟨b, hb⟩ := hg (e y)
  have hb' : Coprod.inl b = Coprod.inr (FreeGroup.of PUnit.unit) :=
    hb.trans (by simp [hy, mul_assoc])
  exact FreeGroup.of_ne_one _ (congrArg Coprod.snd hb').symm

/-- An infinite cyclic group splits over the trivial subgroup. -/
theorem splitsOver_bot_of_zpow {w : G} (h : Function.Bijective (w ^ · : ℤ → G)) :
    Group.SplitsOver (⊥ : Subgroup G) := by
  have key (x : HNNExtension (⊥ : Subgroup G) ⊥ ⊥ (MulEquiv.refl _)) :
      ∃ n : ℤ, HNNExtension.t ^ n = x := by
    induction x using HNNExtension.induction_on with
    | of g => exact ⟨0, by rw [Subsingleton.elim g 1, map_one, zpow_zero]⟩
    | t => exact ⟨1, zpow_one _⟩
    | mul x y hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨n, rfl⟩ := hy
      exact ⟨m + n, zpow_add _ _ _⟩
    | inv x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact ⟨-m, zpow_neg _ _⟩
  refine Or.inr ⟨⊥, ⊥, ⊥, MulEquiv.refl _, w, fun a => ?_, Subgroup.map_bot _, ?_, fun g => ?_⟩
  · rw [Subsingleton.elim a 1]
    simp
  · refine (injective_iff_map_eq_one _).2 fun x hx => ?_
    obtain ⟨n, rfl⟩ := key x
    rw [map_zpow, HNNExtension.lift_t] at hx
    rw [h.1 (hx.trans (zpow_zero w).symm), zpow_zero]
  · obtain ⟨n, rfl⟩ := h.2 g
    exact ⟨HNNExtension.t ^ n, by rw [map_zpow, HNNExtension.lift_t]⟩

/-- A free product of two nontrivial subgroups splits over the trivial subgroup. -/
theorem splitsOver_bot_of_coprod {A B : Subgroup G} (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (h : Function.Bijective (Coprod.lift A.subtype B.subtype)) :
    Group.SplitsOver (⊥ : Subgroup G) := by
  have hinf : A ⊓ B = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun x hx => by
    have h1 : Coprod.inl (⟨x, hx.1⟩ : A) = Coprod.inr (⟨x, hx.2⟩ : B) := h.1 (by simp)
    exact congrArg Subtype.val (congrArg Coprod.fst h1)
  refine Or.inl ⟨fun i => bif i then A else B, fun hA' => hB ?_, fun hB' => hA ?_, ?_, ?_⟩
  · rw [← hinf, show A = ⊤ from hA', top_inf_eq]
  · rw [← hinf, show B = ⊤ from hB', inf_top_eq]
  · rw [iInf_bool_eq]
    exact hinf
  · refine (bijective_amalgamHom_iff ?_).2 h
    rw [iInf_bool_eq]
    exact hinf

/-- **Fixed vertices.**  A group fixes a vertex of each tree on whose edges it acts freely exactly
when it does not split over the trivial subgroup. -/
theorem fixesVertexInTrees_iff :
    LowDimensionalTopology.FixesVertexInTrees G ↔ ¬ Group.SplitsOver (⊥ : Subgroup G) := by
  refine ⟨?_, fun hG V _ T hT => ?_⟩
  · rintro hG (⟨K, h1, h2, h3, h4⟩ | ⟨H, A, B, φ, t, ht, hA, h⟩)
    · exact not_fixesVertexInTrees_of_coprod h1 h2 ((bijective_amalgamHom_iff h3).1 h4) hG
    · exact not_fixesVertexInTrees_of_hnnExtension
        ((Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).1 hA) h hG
  by_cases hc : IsCyclic G
  · obtain ⟨w, hw⟩ := hc.exists_zpow_surjective
    by_contra! hfix
    have hw' (v : V) : w • v ≠ v := fun hv => by
      obtain ⟨g, hg⟩ := hfix v
      obtain ⟨n, rfl⟩ := hw g
      exact hg (MulAction.mem_stabilizer_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 hv) n))
    have := hT.isTree.connected.nonempty
    obtain ⟨E, _, ⟨F⟩⟩ := exists_freeTree T hT.isTree hT.adj
      (fun g a b hab ha hb => hab.ne <| by
        have hg : g = 1 := hT.eq_one hab (by rw [ha, hb, Sym2.eq_swap])
        rwa [hg, one_smul] at ha)
      fun g a b hab ha hb => hT.eq_one hab (by rw [ha, hb])
    obtain ⟨A⟩ := F.exists_axis hw' (Classical.arbitrary V)
    refine hG (splitsOver_bot_of_zpow ⟨fun m n hmn => ?_, hw⟩)
    have h1 := (A.translates_zpow m 0).symm.trans ((congrArg (moveDart · _) hmn).trans
      (A.translates_zpow n 0))
    have h2 := A.edge_injective (congrArg Prod.fst h1)
    simpa [A.period_pos.ne'] using h2
  · refine hT.exists_forall_smul_eq_of_indecomposable hc fun A B h => ?_
    by_contra! hAB
    exact hG (splitsOver_bot_of_coprod hAB.1 hAB.2 h)

end Published3.Links.FixedVertices
