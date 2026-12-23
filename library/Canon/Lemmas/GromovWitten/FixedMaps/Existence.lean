/-
Every numbered graph with stable curves at its vertices gives a fixed map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Pattern
import Canon.Lemmas.GromovWitten.FixedMaps.PowerMap
import Canon.Lemmas.GromovWitten.FixedMaps.Uniqueness
import Canon.Lemmas.RiemannSurface.SphereGenus

/-!
# Fixed maps with given parts

Stable curves at the vertices of a numbered graph are glued with one sphere for every edge.  The map
is constant on the curves and a power of the coordinate on the spheres.

## Main results

* `GromovWitten.FixedMaps.exists_isAssembly`
-/

open Function Set Topology Filter Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten.FixedMaps

/-- A number has as many roots of order `d` as `d` says, if it is not `0`. -/
theorem ncard_pow_eq {d : ℕ} (hd : 0 < d) {w : ℂ} (hw : w ≠ 0) : {z : ℂ | z ^ d = w}.ncard = d := by
  have h := Complex.isPrimitiveRoot_exp d hd.ne'
  have hs : {z : ℂ | z ^ d = w} = (Polynomial.nthRoots d w).toFinset := by
    ext z
    simp [Polynomial.mem_nthRoots hd]
  rw [hs, ncard_coe_finset, Multiset.toFinset_card_of_nodup (h.nthRoots_nodup hw),
    h.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq w hd)]

/-- If a map to the sphere is `z ↦ z ^ d` on disjoint spheres that contain the preimages of a point
other than `0` and `∞`, then there are as many preimages as the degrees say. -/
theorem ncard_preimage_eq {X K : Type*} [Fintype K] {F : X → OnePoint ℂ} {j : K → OnePoint ℂ → X}
    {δ : K → ℕ} (hδ : ∀ k, 0 < δ k) (hj : Injective fun p : K × OnePoint ℂ => j p.1 p.2)
    (hF : ∀ k z, F (j k z) = OnePoint.map (· ^ δ k) z) {w : ℂ} (hw : w ≠ 0)
    (hc : ∀ x, F x = w → ∃ k z, j k z = x) : (F ⁻¹' {(w : OnePoint ℂ)}).ncard = ∑ k, δ k := by
  have hpre : F ⁻¹' {(w : OnePoint ℂ)} =
      ⋃ k, j k '' ((fun z : ℂ => (z : OnePoint ℂ)) '' {z | z ^ δ k = w}) := by
    ext x
    rw [mem_iUnion, mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨k, z, rfl⟩ := hc x hx
      rw [hF] at hx
      induction z using OnePoint.rec with
      | infty => exact absurd hx (OnePoint.infty_ne_coe w)
      | coe z => exact ⟨k, _, ⟨z, OnePoint.coe_injective hx, rfl⟩, rfl⟩
    · rintro ⟨k, _, ⟨z, hz, rfl⟩, rfl⟩
      rw [hF]
      exact congrArg _ hz
  rw [hpre, ncard_iUnion_of_finite, finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ncard_image_of_injective _ fun z z' h =>
      (Prod.mk.inj (hj (a₁ := (k, z)) (a₂ := (k, z')) h)).2,
      ncard_image_of_injective _ OnePoint.coe_injective, ncard_pow_eq (hδ k) hw]
  · exact fun k => ((finite_of_ncard_pos (by
      rw [ncard_pow_eq (hδ k) hw]
      exact hδ k)).image _).image _
  · refine fun k l hkl => disjoint_left.2 ?_
    rintro _ ⟨z, -, rfl⟩ ⟨z', -, h⟩
    exact hkl (Prod.mk.inj (hj (a₁ := (l, z')) (a₂ := (k, z)) h)).1.symm

/-- The sphere with at least three marked points is a stable curve. -/
theorem exists_markedSphere {N : ℕ} (hN : 3 ≤ N) {t : Fin N → OnePoint ℂ} (ht : Injective t) :
    ∃ (B : StableNodalCurve 0 N) (β : RiemannSurface.Biholomorph (OnePoint ℂ) B.carrier),
      B.nodePairs = ∅ ∧ ∀ l, B.mark l = β.toEquiv (t l) := by
  have hg (x : OnePoint ℂ) : Surface.genus (connectedComponent x) = 0 := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact genus_eq_zero_of_homeomorph (Homeomorph.Set.univ _)
  obtain ⟨B, β, h, hβ⟩ := exists_stableNodalCurve (X := OnePoint ℂ) 0 ∅ finite_empty (by simp)
    (by simp) t ht (by simp)
    (fun F hF _ x y => PreconnectedSpace.constant inferInstance hF)
    (by
      rw [finsum_eq_zero_of_forall_eq_zero fun K => ?_, ncard_empty, Nat.card_unique]
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      exact (genus_component x).trans (hg x))
    (fun x => by
      rw [hg, PreconnectedSpace.connectedComponent_eq_univ]
      simpa [ncard_range_of_injective ht])
  exact ⟨B, β, by rw [← h, image_empty], hβ⟩

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ}

/-- **Fixed maps with given parts exist**: stable curves at the vertices of a numbered graph and one
sphere for every cover are glued to a stable map. -/
theorem exists_isAssembly (hN : ∀ v, ¬ IsPoint Γ m v → (slots Γ m v).length = N v)
    (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    (C : ∀ v, StableNodalCurve (Γ.genus v) (N v)) :
    ∃ (f : StableMap g (h + n) d) (i : ∀ v, (C v).carrier → f.curve.carrier)
      (j : Fin e → OnePoint ℂ → f.curve.carrier), IsAssembly Γ m C f i j := by
  classical
  obtain ⟨B, β, hB, hβ⟩ := exists_markedSphere le_rfl
    (t := ![endPoint false, endPoint true, ((1 : ℂ) : OnePoint ℂ)]) fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [endPoint] at hij ⊢
  let Cs : ∀ p : PartIndex Γ m, StableNodalCurve (partGenus Γ m p) (partPoints Γ m N p) :=
    fun p => Sum.rec (motive := fun p => StableNodalCurve (partGenus Γ m p) (partPoints Γ m N p))
      (fun v => C v) (fun _ => B) p
  obtain ⟨r, leg, hpat, hleg⟩ := exists_isGluingPattern hN hpt
  obtain ⟨D, -, i, hi, hb, hn, hm⟩ := exists_isGluing hpat Cs
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_of_comp_sigmaMk fun p => (hi p).1)
    (isOpenEmbedding_of_partition (fun p => (hi p).2) hb.1) hb
  set j : Fin e → OnePoint ℂ → D.carrier := fun k => i (.inr k) ∘ β.toEquiv with hj
  -- the map
  obtain ⟨F, hF, hFv, hFk⟩ : ∃ F : D.carrier → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      (∀ v x, F (i (.inl v) x) = endPoint v.1.isRight) ∧
      ∀ k z, F (j k z) = OnePoint.map (· ^ (Γ.degree k : ℕ)) z := by
    let G : (Σ p, (Cs p).carrier) → OnePoint ℂ := fun q =>
      Sum.rec (motive := fun p => (Cs p).carrier → OnePoint ℂ) (fun v _ => endPoint v.1.isRight)
        (fun k y => OnePoint.map (· ^ (Γ.degree k : ℕ)) (β.toEquiv.symm y)) q.1 q.2
    have hG (q : Σ p, (Cs p).carrier) : (G ∘ E.toEquiv.symm) (i q.1 q.2) = G q :=
      congrArg G (E.toEquiv.symm_apply_eq.2 (congrFun hE q).symm)
    refine ⟨G ∘ E.toEquiv.symm, MDifferentiable.comp (mdifferentiable_of_comp_sigmaMk ?_)
      E.mdifferentiable_invFun, fun v x => hG ⟨.inl v, x⟩, fun k z =>
        (hG ⟨.inr k, β.toEquiv z⟩).trans (congrArg (OnePoint.map (· ^ (Γ.degree k : ℕ)))
          (β.toEquiv.symm_apply_apply z))⟩
    rintro (v | k)
    · exact mdifferentiable_const
    · exact (mdifferentiable_map_pow (Γ.degree_pos k).ne').comp β.mdifferentiable_invFun
  have hFe (s : Fin e × Bool) : F (j s.1 (endPoint s.2)) = endPoint s.2 := by
    rw [hFk]
    obtain ⟨k, s⟩ := s
    cases s <;> simp [endPoint, (Γ.degree_pos k).ne']
  -- the nodes
  have htip (s) : i (tip Γ m N s).1 ((Cs (tip Γ m N s).1).mark (tip Γ m N s).2) =
      j s.1 (endPoint s.2) := congrArg (i (.inr s.1)) ((hβ _).trans (by
        obtain ⟨k, s⟩ := s
        cases s <;> rfl))
  have hnode (z) : z ∈ D.nodePairs ↔
      (∃ v : {v // ¬ IsPoint Γ m v}, z ∈ Sym2.map (i (.inl v)) '' (C v).nodePairs) ∨
      (∃ (v : {v // ¬ IsPoint Γ m v}) (x : Fin (N v)) (s : Fin e × Bool),
        (slots Γ m v)[(x : ℕ)]? = some (Sum.inl s) ∧
          z = s(i (.inl v) ((C v).mark x), j s.1 (endPoint s.2))) ∨
      ∃ s t, s ≠ t ∧ slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t) ∧
        IsPoint Γ m (slotVertex Γ m (.inl s)) ∧
        z = s(j s.1 (endPoint s.2), j t.1 (endPoint t.2)) := by
    rw [hn]
    constructor
    · rintro (hz | ⟨w, hw, rfl⟩)
      · obtain ⟨v | k, hz⟩ := mem_iUnion.1 hz
        · exact .inl ⟨v, hz⟩
        · obtain ⟨w, hw, -⟩ := hz
          exact absurd (hB ▸ hw : w ∈ (∅ : Set (Sym2 B.carrier))) (notMem_empty w)
      · rcases hw with ⟨v, x, s, hx, rfl⟩ | ⟨s, t, hst, hv, hs, rfl⟩
        · refine .inr (.inl ⟨v, x, s, hx, ?_⟩)
          rw [Sym2.map_mk, htip]
          rfl
        · refine .inr (.inr ⟨s, t, hst, hv, hs, ?_⟩)
          rw [Sym2.map_mk, htip, htip]
    · rintro (⟨v, hz⟩ | ⟨v, x, s, hx, rfl⟩ | ⟨s, t, hst, hv, hs, rfl⟩)
      · exact .inl (mem_iUnion.2 ⟨.inl v, hz⟩)
      · refine .inr ⟨_, .inl ⟨v, x, s, hx, rfl⟩, ?_⟩
        rw [Sym2.map_mk, htip]
        rfl
      · refine .inr ⟨_, .inr ⟨s, t, hst, hv, hs, rfl⟩, ?_⟩
        rw [Sym2.map_mk, htip, htip]
  have hnodeF : ∀ z ∈ D.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y := by
    intro z hz x hx y hy
    rcases (hnode z).1 hz with ⟨v, w, hw, rfl⟩ | ⟨v, x', s, hx', rfl⟩ | ⟨s, t, hst, hv, hs, rfl⟩
    · obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hx
      obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hy
      rw [hFv, hFv]
    · have h : F (i (.inl v) ((C v).mark x')) = F (j s.1 (endPoint s.2)) := by
        rw [hFv, hFe, ← slotVertex_of_getElem? hx', isRight_slotVertex]
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
      exacts [rfl, h, h.symm, rfl]
    · have h : F (j s.1 (endPoint s.2)) = F (j t.1 (endPoint t.2)) := by
        rw [hFe, hFe, ← isRight_slotVertex (Γ := Γ) (m := m) s, hv, isRight_slotVertex]
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
      exacts [rfl, h, h.symm, rfl]
  -- the parts
  have hbj : Bijective (Sum.elim
      (fun p : Σ v : {v // ¬ IsPoint Γ m v}, (C v).carrier => i (.inl p.1) p.2)
      fun p : Fin e × OnePoint ℂ => j p.1 p.2) := by
    refine (congrArg Bijective (funext ?_)).mp (hb.comp ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight fun _ => β.toEquiv))).trans
        (Equiv.sumSigmaDistrib fun p => (Cs p).carrier).symm).bijective)
    rintro (p | p) <;> rfl
  have hdeg {w : ℂ} (hw : w ≠ 0) : (F ⁻¹' {(w : OnePoint ℂ)}).ncard = d := by
    refine (ncard_preimage_eq Γ.degree_pos (fun p q h => Sum.inr_injective
      (hbj.1 (a₁ := .inr p) (a₂ := .inr q) h)) hFk hw fun y hy => ?_).trans Γ.degree_sum
    obtain ⟨p | p, rfl⟩ := hbj.2 y
    · rw [Sum.elim_inl, hFv] at hy
      cases h : p.1.1.isRight <;> rw [h] at hy
      · exact absurd (OnePoint.coe_injective hy).symm hw
      · exact absurd hy (OnePoint.infty_ne_coe w)
    · exact ⟨p.1, p.2, rfl⟩
  have hstab (x : D.carrier) (hx : ∀ y ∈ connectedComponent x, F y = F x) :
      ∃ v : {v // ¬ IsPoint Γ m v}, connectedComponent x ⊆ range (i (.inl v)) := by
    obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hbj.2 x
    · refine ⟨v, ?_⟩
      rw [Sum.elim_inl, connectedComponent_apply (fun p => (hi p).2) hb (.inl v) x]
      exact image_subset_range _ _
    · have hc : Continuous (j k) :=
        (hi (.inr k)).2.continuous.comp β.mdifferentiable_toFun.continuous
      have hk (z') : F (j k z') = F (j k z) := hx _
        ((isPreconnected_range hc).subset_connectedComponent (mem_range_self z) (mem_range_self z'))
      exact absurd ((hFe (k, false)).symm.trans ((hk _).trans ((hk _).symm.trans (hFe (k, true)))))
        (OnePoint.coe_ne_infty _)
  have := D.compactSpace
  let f : StableMap g (h + n) d :=
    { curve :=
        { carrier := D.carrier
          nodes := D.nodes
          node := D.node
          mark := fun y => D.mark (y.castAdd r)
          injective_branch := D.injective_branch
          injective_mark := D.injective_mark.comp (Fin.castAdd_injective _ _)
          mark_ne_branch := fun y => D.mark_ne_branch _ }
      toFun := F
      connected := D.connected
      genus_eq := D.genus_eq
      mdifferentiable := hF
      toFun_node := fun k => hnodeF _ ⟨k, rfl⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)
      finite_ncard_ne := by
        refine ((finite_singleton ((0 : ℂ) : OnePoint ℂ)).insert ∞).subset fun q hq => ?_
        induction q using OnePoint.rec with
        | infty => exact mem_insert _ _
        | coe w => exact mem_insert_of_mem _ (congrArg _ (by_contra fun hw => hq (hdeg hw)))
      stable := fun x hx => by
        obtain ⟨v, hv⟩ := hstab x hx
        refine (three_le_genus_add_ncard D x).trans (Nat.add_le_add_left (ncard_le_ncard
          (subset_inter ?_ inter_subset_right) ((((finite_range _).union
            (finite_range _))).inter_of_left _)) _)
        rintro y ⟨⟨l, rfl⟩ | hy, hyx⟩
        · obtain ⟨x', hx'⟩ := hv hyx
          obtain ⟨x, hlx, -⟩ := eq_markOf_of_apply_eq (Cs := Cs) hb.1 ((hm l).symm.trans hx'.symm)
          have hlt : (x : ℕ) < (slots Γ m v).length := (hN v v.2).symm ▸ x.2
          rcases hs : (slots Γ m v)[(x : ℕ)] with s | y
          · exact absurd (hlx ▸ Sym2.mem_mk_left (seat v x) (tip Γ m N s)) (hpat.leg_notMem l _
              (.inl ⟨v, x, s, List.getElem?_eq_some_iff.2 ⟨hlt, hs⟩, rfl⟩))
          · exact .inr ⟨y, congrArg D.mark (hpat.injective_leg
              (((hleg y).1 v x (List.getElem?_eq_some_iff.2 ⟨hlt, hs⟩)).trans hlx.symm))⟩
        · exact .inl ((range_branch_eq D).ge hy) }
  obtain ⟨x₀⟩ : Nonempty D.carrier := nonempty_carrier D
  refine ⟨f, fun v => if hv : IsPoint Γ m v then fun _ => x₀ else i (.inl ⟨v, hv⟩), j, hN,
    fun v hv => ?_, fun k => ?_, ?_, fun z => ?_, fun v x y hv hx => ?_, fun y s hy hs => ?_⟩
  · rw [dif_neg hv]
    exact ⟨(hi _).1, (hi _).2, hFv ⟨v, hv⟩⟩
  · exact ⟨(hi _).1.comp β.mdifferentiable_toFun,
      (hi _).2.comp (biholHomeomorph β).isOpenEmbedding, hFk k⟩
  · refine (congrArg Bijective (funext ?_)).mp hbj
    rintro (⟨⟨v, hv⟩, x⟩ | p)
    · simp only [Sum.elim_inl, dif_neg hv]
    · rfl
  · refine (hnode z).trans (or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ Iff.rfl))
    · rintro ⟨⟨v, hv⟩, hz⟩
      exact ⟨v, hv, by rwa [dif_neg hv]⟩
    · rintro ⟨v, hv, hz⟩
      exact ⟨⟨v, hv⟩, by rwa [dif_neg hv] at hz⟩
    · rintro ⟨⟨v, hv⟩, x, s, hx, hz⟩
      exact ⟨v, x, s, hv, hx, by rwa [dif_neg hv]⟩
    · rintro ⟨v, x, s, hv, hx, hz⟩
      exact ⟨⟨v, hv⟩, x, s, hx, by rwa [dif_neg hv] at hz⟩
  · rw [dif_neg hv]
    refine (hm _).trans ?_
    rw [(hleg y).1 ⟨v, hv⟩ x hx]
    rfl
  · refine (hm _).trans ?_
    rw [(hleg y).2 s hy hs, htip]

end GromovWitten.FixedMaps
