/-
Every torus of a closed tree splits it into two rooted trees.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.NodeInduction

/-!
# The tori of closed trees

Every torus of a closed tree of pieces splits it into two rooted trees, and its group is the amalgam
of theirs.  So each subtree can be seen together with what lies outside, as a closed tree again.

## Main definitions

* `GraphManifold.IsSplit`: the group of a closed tree with the map of the torus in the middle.

## Main results

* `GraphManifold.IsSplit.symm`: the two trees may be exchanged.
* `GraphManifold.isSplit_node_iff`: if one tree has a node, the group is that of this node.
* `GraphManifold.IsNodeGroup.isSplit_one`, `GraphManifold.IsNodeGroup.isSplit_two`: the splittings
  along the tori of a node.
-/

open Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The group `G` is that of the closed tree made of `s` and `t`, and `ψ` is the map of the group of
the torus between them, in the coordinates of `s`. -/
def IsSplit (s : Code) (A : Gluing) (t : Code) (G : Type u) [Group G] (ψ : Lattice →* G) : Prop :=
  ∃ (S T : Type u) (_ : Group S) (_ : Group T) (f : Lattice →* S) (g : Lattice →* T) (k : S →* G)
    (l : T →* G), s.IsGroup S f ∧ t.IsGroup T g ∧ IsAmalgam (f.comp A.hom) g k l ∧ k.comp f = ψ

/-- The group of a closed tree is split by the torus in the middle. -/
theorem ClosedCode.IsGroup.exists_isSplit {c : ClosedCode} {G : Type u} [Group G]
    (h : c.IsGroup G) : ∃ ψ, IsSplit c.left c.gluing c.right G ψ := by
  obtain ⟨S, T, _, _, f, g, k, l, hs, ht, hl, hu⟩ := h
  exact ⟨_, S, T, _, _, f, g, k, l, hs, ht, ⟨hl, hu⟩, rfl⟩

/-- The inverse gluing acts by the inverse map. -/
theorem Gluing.hom_symm_hom (A : Gluing) (v : Lattice) : A.hom (A.symm.hom v) = v := by
  have h : A.1 * A.symm.1 = 1 := by simp [Gluing.symm, Matrix.mul_adjugate, A.2]
  refine Multiplicative.toAdd.injective ?_
  change A.1.mulVec (A.symm.1.mulVec v.toAdd) = v.toAdd
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- The amalgam along a gluing, seen from the other side. -/
theorem IsAmalgam.symm {S T G : Type u} [Group S] [Group T] [Group G] {A : Gluing}
    {f : Lattice →* S} {g : Lattice →* T} {k : S →* G} {l : T →* G}
    (h : IsAmalgam (f.comp A.hom) g k l) : IsAmalgam (g.comp A.symm.hom) f l k := by
  have key {H : Type u} [Group H] {k : S →* H} {l : T →* H} :
      k.comp f = l.comp (g.comp A.symm.hom) ↔ l.comp g = k.comp (f.comp A.hom) := by
    refine ⟨fun h => MonoidHom.ext fun v => ?_, fun h => MonoidHom.ext fun v => ?_⟩
    · have h1 := DFunLike.congr_fun h (A.hom v)
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
        A.hom_injective (A.hom_symm_hom _)] at h1
      exact h1.symm
    · have h1 := DFunLike.congr_fun h (A.symm.hom v)
      simp only [MonoidHom.comp_apply, A.hom_symm_hom] at h1 ⊢
      exact h1.symm
  exact ⟨key.2 h.comp_eq, fun H _ l' k' h' => (h.existsUnique H k' l' (key.1 h')).imp fun _ h =>
    ⟨h.1.symm, fun y hy => h.2 y hy.symm⟩⟩

/-- The two trees may be exchanged. -/
theorem IsSplit.symm {s t : Code} {A : Gluing} {G : Type u} [Group G] {ψ : Lattice →* G}
    (h : IsSplit s A t G ψ) : IsSplit t A.symm s G (ψ.comp A.hom) := by
  obtain ⟨S, T, _, _, f, g, k, l, hs, ht, hG, rfl⟩ := h
  exact ⟨T, S, _, _, g, f, l, k, ht, hs, hG.symm, hG.comp_eq⟩

variable {A B C : Gluing} {r s t : Code} {G : Type u} [Group G] {ψ : Lattice →* G}

/-- If the left tree has a node, the group is that of this node, with three trees. -/
theorem isSplit_node_iff : IsSplit (.node A s B t) C r G ψ ↔ ∃ p : PantsGroup →* G,
    p.comp (peripheral 0) = ψ ∧ IsNodeGroup ![C, A, B] ![some r, some s, some t] G p := by
  constructor
  · rintro ⟨W, R, _, _, q, g, k, l, hW, hR, hG, rfl⟩
    exact hW.exists_isNodeGroup hR hG
  · rintro ⟨p, rfl, S, _, f, k, hS, hc, hk, hu⟩
    obtain ⟨W, _, p₀, k₀, h₀⟩ := exists_isPartialNode ![C, A, B] f {1, 2}
    have hD (i : Fin 3) : i ∈ (insert 0 {1, 2} : Set (Fin 3)) := by fin_cases i <;> simp
    have hn (i : Fin 3) : ![some r, some s, some t] i ≠ none := by fin_cases i <;> simp
    have h : IsPartialNode ![C, A, B] f (insert 0 {1, 2}) p k :=
      ⟨fun i _ => hk i (hn i), fun i hi => absurd (hD i) hi,
        fun H _ p' k' hk' _ => hu H p' k' fun i _ => hk' i (hD i)⟩
    obtain ⟨κ, h1, h2⟩ := h.exists_isAmalgam (by simp) h₀
    refine ⟨W, S 0, _, _, p₀.comp (peripheral 0), f 0, κ, k 0, ⟨S 1, S 2, _, _, f 1, f 2, p₀, k₀ 1,
      k₀ 2, hc 1 s rfl, hc 2 t rfl, h₀.comp_eq 1 (by simp), h₀.comp_eq 2 (by simp), rfl,
      fun H _ p' k' l' hk' hl' => ?_⟩, hc 0 r rfl, h2, by rw [← h1]; rfl⟩
    obtain ⟨a, ⟨h3, h4⟩, h5⟩ := h₀.existsUnique H p' (fun | 0 => 1 | 1 => k' | 2 => l')
      (fun | 0 => by simp | 1 => fun _ => hk' | 2 => fun _ => hl')
      (fun | 0 => fun _ => rfl | 1 => by simp | 2 => by simp)
    exact ⟨a, ⟨h3, h4 1, h4 2⟩, fun b hb => h5 b ⟨hb.1, fun
      | 0 => by rw [h₀.eq_one 0 (by simp), MonoidHom.comp_one]
      | 1 => hb.2.1
      | 2 => hb.2.2⟩⟩

/-- The boundary circles of the pair of pants can be rotated. -/
theorem exists_rotation : ∃ σ : PantsGroup ≃* PantsGroup,
    ∀ i, σ.toMonoidHom.comp (peripheral i) = peripheral (i + 1) := by
  let f : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![.of 1, (.of 0 * .of 1)⁻¹]
  have hf (i) : f (boundaryWord i) = boundaryWord (i + 1) := by
    fin_cases i <;> simp [f, boundaryWord]
  have h1 : (f.comp f).comp f = .id _ := FreeGroup.ext_hom _ _ fun i => by
    have h2 (i) : f (f (f (boundaryWord i))) = boundaryWord i := by
      rw [hf, hf, hf]
      fin_cases i <;> rfl
    fin_cases i
    exacts [h2 1, h2 2]
  refine ⟨(MonoidHom.toMulEquiv f (f.comp f) h1 h1).prodCongr (.refl _), fun i =>
    MonoidHom.ext fun v => Prod.ext ?_ rfl⟩
  exact (map_zpow f _ _).trans (congrArg (· ^ _) (hf i))

/-- The trees at a node can be rotated. -/
theorem IsNodeGroup.rotate {r s t : Option Code} {p : PantsGroup →* G}
    (h : IsNodeGroup ![C, A, B] ![r, s, t] G p) : ∃ q : PantsGroup →* G,
      (∀ i, q.comp (peripheral i) = p.comp (peripheral (i + 1))) ∧
        IsNodeGroup ![A, B, C] ![s, t, r] G q := by
  obtain ⟨σ, hσ⟩ := exists_rotation
  obtain ⟨S, _, f, k, hS, hc, hk, hu⟩ := h
  have hp (i) : (p.comp σ.toMonoidHom).comp (peripheral i) = p.comp (peripheral (i + 1)) :=
    congrArg p.comp (hσ i)
  refine ⟨p.comp σ.toMonoidHom, hp, fun | 0 => S 1 | 1 => S 2 | 2 => S 0,
    fun | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance,
    fun | 0 => f 1 | 1 => f 2 | 2 => f 0, fun | 0 => k 1 | 1 => k 2 | 2 => k 0,
    fun | 0 => hS 1 | 1 => hS 2 | 2 => hS 0, fun | 0 => hc 1 | 1 => hc 2 | 2 => hc 0, ?_, ?_⟩
  · exact fun
      | 0 => fun h => (hk 1 h).trans (congrArg (MonoidHom.comp · A.hom) (hp 0).symm)
      | 1 => fun h => (hk 2 h).trans (congrArg (MonoidHom.comp · B.hom) (hp 1).symm)
      | 2 => fun h => (hk 0 h).trans (congrArg (MonoidHom.comp · C.hom) (hp 2).symm)
  · intro H _ p' k' hk'
    have hp' (i) : (p'.comp σ.symm.toMonoidHom).comp (peripheral (i + 1)) =
        p'.comp (peripheral i) := by
      rw [← hσ]
      exact MonoidHom.ext fun v => congrArg p' (σ.symm_apply_apply _)
    obtain ⟨a, ⟨h1, h2⟩, h3⟩ := hu H (p'.comp σ.symm.toMonoidHom)
      (fun | 0 => k' 2 | 1 => k' 0 | 2 => k' 1) fun
        | 0 => fun h => (hk' 2 h).trans (congrArg (MonoidHom.comp · C.hom) (hp' 2).symm)
        | 1 => fun h => (hk' 0 h).trans (congrArg (MonoidHom.comp · A.hom) (hp' 0).symm)
        | 2 => fun h => (hk' 1 h).trans (congrArg (MonoidHom.comp · B.hom) (hp' 1).symm)
    refine ⟨a, ⟨?_, fun | 0 => h2 1 | 1 => h2 2 | 2 => h2 0⟩, fun b hb =>
      h3 b ⟨?_, fun | 0 => hb.2 2 | 1 => hb.2 0 | 2 => hb.2 1⟩⟩
    · rw [← MonoidHom.comp_assoc, h1]
      exact MonoidHom.ext fun x => congrArg p' (σ.symm_apply_apply x)
    · rw [← hb.1]
      exact MonoidHom.ext fun x => congrArg (b.comp p) (σ.apply_symm_apply x).symm

/-- The group of a node is split by its first torus. -/
theorem IsNodeGroup.isSplit_one {p : PantsGroup →* G}
    (h : IsNodeGroup ![C, A, B] ![some r, some s, some t] G p) :
    IsSplit (.node B t C r) A s G (p.comp (peripheral 1)) := by
  obtain ⟨q, hq, h'⟩ := h.rotate
  exact isSplit_node_iff.2 ⟨q, hq 0, h'⟩

/-- The group of a node is split by its second torus. -/
theorem IsNodeGroup.isSplit_two {p : PantsGroup →* G}
    (h : IsNodeGroup ![C, A, B] ![some r, some s, some t] G p) :
    IsSplit (.node C r A s) B t G (p.comp (peripheral 2)) := by
  obtain ⟨q, hq, h'⟩ := h.rotate
  exact hq 1 ▸ h'.isSplit_one

end FurtherProofs.GraphManifold
