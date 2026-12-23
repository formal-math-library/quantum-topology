/-
Towers along copies of circles on a face of a double.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TowersAgree
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.BodyTowers
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Faces

/-!
# Towers on a face

Circles of a based surface are copied to a face of its double. The copies of a system are a system,
and each of them has a dual circle that bounds in the lens. So for each complete system of a
handlebody there is a tower along the copies of its circles that makes the lens, and its bends
depend on the handlebody only.

## Main definitions

* `FurtherProofs.FloerNaturality.Tower.IsOnFace`: towers along the copies of a complete system.

## Main results

* `FurtherProofs.FloerNaturality.IsFace.isCircleSystem`, `IsFace.hasDuals`: copies of circles;
* `FurtherProofs.FloerNaturality.IsFace.exists_isAlong`: composites of births along copies;
* `FurtherProofs.FloerNaturality.IsFace.exists_isOnFace`: towers on a face exist;
* `FurtherProofs.FloerNaturality.Tower.IsOnFace.towerBend_eq`: their bends.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F D : BasedSurface} {O : Set F} {u : F → D}
  {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point} {U : Body D}

/-- Some circles that are finitely many are compact together. -/
theorem BasedSurface.isCompact_sUnion {A : Set (Set F)} (hA : A.Finite)
    (h : ∀ S ∈ A, ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range = S) : IsCompact (⋃₀ A) :=
  hA.isCompact_sUnion fun S hS => by
    obtain ⟨γ, rfl⟩ := h S hS
    exact γ.isCompact_range

namespace IsFace

variable (hu : IsFace O u p q U)
include hu

/-- The copy of a circle. -/
theorem exists_range_eq {γ : SimpleClosedCurve (𝓡 2) F} (h : γ.range ⊆ O) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) D, (∀ t, γ' t = u (γ t)) ∧ γ'.range = u '' γ.range := by
  obtain ⟨γ', h'⟩ := hu.exists_copy γ h
  exact ⟨γ', h', (congrArg range (funext h')).trans (range_comp u γ)⟩

/-- **The copies of a system** of circles are a system. -/
theorem isCircleSystem {c : Set (Set F)} (hc : F.IsCircleSystem c) (hO : ∀ S ∈ c, S ⊆ O) :
    D.IsCircleSystem ((u '' ·) '' c) where
  finite := hc.finite.image _
  exists_curve := by
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨γ, rfl⟩ := hc.exists_curve S hS
    obtain ⟨γ', -, h⟩ := hu.exists_range_eq (hO _ hS)
    exact ⟨γ', h⟩
  disjoint := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl := hu.injOn (hO _ hS' hy) (hO _ hS hx) hxy
    exact disjoint_left.1 (hc.disjoint hS hS' fun h => hne (congrArg _ h)) hx hy
  notMem := by
    rintro _ ⟨S, hS, rfl⟩ ⟨x, hx, h⟩
    exact hu.point_notMem ⟨x, hO _ hS hx, h⟩
  isConnected := by
    rw [← image_sUnion]
    exact hu.isConnected_compl (isCompact_sUnion hc.finite hc.exists_curve) (sUnion_subset hO)
      hc.isConnected

/-- **Dual circles of copies** of circles each of which has a point off the others. -/
theorem hasDuals {A : Set (Set F)} (hA : A.Finite)
    (hc : ∀ S ∈ A, ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range = S) (hO : ∀ S ∈ A, S ⊆ O)
    (h : IsConnected (⋃₀ A)ᶜ) (hx : ∀ S ∈ A, ∃ x ∈ S, ∀ S' ∈ A, S' ≠ S → x ∉ S') :
    U.HasDuals ((u '' ·) '' A) := by
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨γ, rfl⟩ := hc S hS
  obtain ⟨γ', hγ', hr⟩ := hu.exists_range_eq (hO _ hS)
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hx _ hS
  have hcl : IsClosed (⋃₀ (A \ {γ.range})) :=
    (isCompact_sUnion (hA.subset sdiff_subset) fun S hS => hc S hS.1).isClosed
  obtain ⟨δ, hw, hδ, ht, hδγ⟩ := hu.exists_dual (isCompact_sUnion hA hc) (sUnion_subset hO) h
    (subset_sUnion_of_mem hS) hγ' (s := s) fun h => by
      obtain ⟨S', hS', h'⟩ := closure_minimal (t := ⋃₀ (A \ {γ.range})) (by
        rintro x ⟨⟨S', hS', hx⟩, hx'⟩
        exact ⟨S', ⟨hS', fun h => hx' (h ▸ hx)⟩, hx⟩) hcl h
      exact hs S' hS'.1 hS'.2 h'
  have hmem : γ' s ∈ δ.range := (hδγ.ge rfl).1
  refine ⟨γ', δ, hr, hw, hδ, ht, ⟨γ' s, ?_⟩, ?_⟩
  · refine Subset.antisymm (fun y hy => hδγ.le ⟨hy.2, image_mono (subset_sUnion_of_mem hS) hy.1⟩) ?_
    rintro _ rfl
    exact ⟨hr.le ⟨s, rfl⟩, hmem⟩
  · rintro _ ⟨S', hS', rfl⟩ hne
    refine disjoint_left.2 ?_
    rintro _ hy ⟨z, hz, rfl⟩
    have h1 : u z = γ' s := hδγ.le ⟨hy, mem_image_of_mem _ ⟨S', hS', hz⟩⟩
    obtain rfl := hu.injOn (hO _ hS' hz) (hO _ hS ⟨s, rfl⟩) (h1.trans (hγ' s))
    exact hs S' hS' (fun h => hne (congrArg _ h)) hz

end IsFace

variable {C : Type u} [Category.{v} C]

/-- Composites of births along a system are along every system on which the same local cocycles have
potentials. -/
theorem BendTheory.Arrow.IsAlong.of_killed {T : BendTheory C} (hT : T.Commutes)
    (hB : T.BirthsAgree) {G H : Type*} [Group G] [Group H] {ι : FundamentalGroup F F.point →* G}
    {κ : G →* H} {P : T.Pair F} (hP : T.upper P = (κ.comp ι).ker)
    {ρ : FundamentalGroup D D.point →* G} {c c' : Set (Set D)} {x : T.Arrow P D}
    (hx : BendTheory.Arrow.IsAlong ι κ P ρ c x) (hc : D.IsCircleSystem c)
    (hc' : D.IsCircleSystem c') (h : ∀ {G' : Type} [Group G'] {φ : D → D → G'}, D.IsCocycle φ →
      ((∀ S ∈ c, Killed φ S) ↔ ∀ S ∈ c', Killed φ S)) :
    BendTheory.Arrow.IsAlong ι κ P ρ c' x := by
  obtain ⟨n, a, ha, rfl⟩ := hc.exists_isSystem
  obtain ⟨m, b, hb, rfl⟩ := hc'.exists_isSystem
  obtain ⟨τ, hab⟩ := exists_systemMoves ha hb
    (fun j => isKilledBy_of_killed ha.notMem (hb.notMem j) fun {G} _ φ hφ h' =>
      (h hφ).1 (forall_mem_range.2 h') _ ⟨j, rfl⟩)
    (fun i => isKilledBy_of_killed hb.notMem (ha.notMem i) fun {G} _ φ hφ h' =>
      (h hφ).2 (forall_mem_range.2 h') _ ⟨i, rfl⟩)
  have h1 : ∀ {d}, Relation.ReflTransGen IsSystemMove a d →
      BendTheory.Arrow.IsAlong ι κ P ρ (circleSet d) x := fun h => by
    induction h with
    | refl => exact hx
    | tail _ h ih => exact ih.of_move hT hB hP h
  have h2 : circleSet (b ∘ τ) = circleSet b := τ.surjective.range_comp fun i => (b i).range
  exact h2 ▸ h1 hab

/-- **Composites of births along the copies** of a complete system. -/
theorem IsFace.exists_isAlong (hu : IsFace O u p q U) {T : BendTheory C} (hT : T.Commutes)
    (hB : T.BirthsAgree) {X : Body F} [X.Normal] {P : T.Pair F} (hP : T.upper P = X) {n : ℕ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : X.IsCompleteSystem a)
    (haO : ∀ i, (a i).range ⊆ O) : ∃ x : T.Arrow P D, BendTheory.Arrow.IsAlong
      ((MonoidHom.id _).prod (QuotientGroup.mk' X)) (MonoidHom.snd _ _) P (foldHom p q X)
        ((u '' ·) '' circleSet a) x := by
  obtain ⟨t, ht, hφ⟩ := hu.exists_tower ha haO
  obtain ⟨c, hc, hx, hφ'⟩ := T.exists_isAlong P t ht
  have hs : IsSystem a := ⟨ha.isOfSystem.1, ha.isOfSystem.2.1, ha.isOfSystem.2.2.1⟩
  refine ⟨_, hx.of_killed hT hB ?_ hc (hu.isCircleSystem hs.isCircleSystem
    (forall_mem_range.2 haO)) fun h => ((hφ' h).symm.trans (hφ h)).trans ?_⟩
  · exact hP.trans (QuotientGroup.ker_mk' X).symm
  · rw [circleSet, ← range_comp, forall_mem_range]
    rfl

/-- The tower is along the copies of a complete system of `X` on a face of the double, and it makes
the lens `U` from `X`. -/
def Tower.IsOnFace (O : Set F) (u : F → D)
    (p q : FundamentalGroup D D.point →* FundamentalGroup F F.point) (U : Body D) (X : Body F)
    [X.Normal] (t : Tower F D) : Prop :=
  ∃ (n : ℕ) (a : Fin n → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a ∧
    (∀ i, (a i).range ⊆ O) ∧ t.IsAlong ((MonoidHom.id _).prod (QuotientGroup.mk' X)) X
      (foldHom p q X) U ((u '' ·) '' circleSet a)

variable {X : Body F} [X.Normal] {M : ModelTheory bodyPairs C} {P : BodyPair F} {t t' : Tower F D}

/-- The lens dies when the double is folded. -/
theorem IsFace.le_ker_foldHom (hu : IsFace O u p q U) (X : Body F) [X.Normal] :
    U ≤ ((MonoidHom.snd _ _).comp (foldHom p q X)).ker := fun x hx => by
  have h : q x = 1 := hu.lens_le hx
  exact (congrArg (QuotientGroup.mk' X) h).trans (map_one _)

/-- **Towers on a face** exist. -/
theorem IsFace.exists_isOnFace (hu : IsFace O u p q U) (hT : M.toBendTheory.Commutes)
    (hB : M.toBendTheory.BirthsAgree)
    (hU : ∃ (g : ℕ) (c : Fin g → SimpleClosedCurve (𝓡 2) D), U.IsCompleteSystem c)
    (hP : P.upper = X) {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : X.IsCompleteSystem a)
    (haO : ∀ i, (a i).range ⊆ O) : ∃ t : Tower F D, t.IsOnFace O u p q U X := by
  obtain ⟨x, hx⟩ := hu.exists_isAlong hT hB hP ha haO
  have hs : IsSystem a := ⟨ha.isOfSystem.1, ha.isOfSystem.2.1, ha.isOfSystem.2.2.1⟩
  have hc := hs.isCircleSystem
  obtain ⟨t, ht⟩ := hx.exists_tower (hP.trans (QuotientGroup.ker_mk' X).symm)
    (hu.isCircleSystem hc (forall_mem_range.2 haO)) hU
    (hu.hasDuals hc.finite hc.exists_curve (forall_mem_range.2 haO) hc.isConnected fun S hS => by
      obtain ⟨γ, rfl⟩ := hc.exists_curve S hS
      exact ⟨γ 0, ⟨0, rfl⟩, fun S' hS' hne h =>
        disjoint_left.1 (hc.disjoint hS' hS hne) h ⟨0, rfl⟩⟩)
    (hu.le_ker_foldHom X)
  exact ⟨t, n, a, ha, haO, hP ▸ ht⟩

namespace Tower.IsOnFace

variable (hu : IsFace O u p q U) (h : t.IsOnFace O u p q U X)
include hu h

/-- The homomorphisms of a tower on a face. -/
theorem isOver : t.IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' X)) (MonoidHom.snd _ _)
    (foldHom p q X) := by
  obtain ⟨n, a, ha, haO, h⟩ := h
  exact h.isOver (hu.le_ker_foldHom X)

/-- **The discs of a tower on a face**: those of the copies of all circles that bound. -/
theorem extends_iff {G : Type} [Group G] {φ : D → D → G} (hφ : D.IsCocycle φ) : t.Extends φ ↔
    ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ O → X.Bounds γ → Killed φ (u '' γ.range) := by
  obtain ⟨n, a, ha, haO, h⟩ := h
  have hs : IsSystem a := ⟨ha.isOfSystem.1, ha.isOfSystem.2.1, ha.isOfSystem.2.2.1⟩
  rw [h.extends_iff (hu.isCircleSystem hs.isCircleSystem (forall_mem_range.2 haO)) hφ]
  refine ⟨fun h γ hγ hX => hu.killed ha haO hφ (fun i => h _ ⟨_, ⟨i, rfl⟩, rfl⟩) hγ hX, ?_⟩
  rintro h _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact h _ (haO i) (ha.isOfSystem.2.2.2.2.1 i)

/-- **The bends of towers on a face** depend on the handlebody only. -/
theorem towerBend_eq (hT : M.toBendTheory.TowersAgree) (h' : t'.IsOnFace O u p q U X)
    (hP : P.upper = X) (hp : M.toBendTheory.towerPair t P = M.toBendTheory.towerPair t' P) :
    (M.toBendTheory.towerBend t P).hom ≫ eqToHom (congrArg M.toBendTheory.obj hp) =
      (M.toBendTheory.towerBend t' P).hom := by
  have hr : (Diffeo.refl D).IsTrivial := .id _
  have h1 : ∀ {A B : M.toBendTheory.Pair D} (e : A = B)
      (hg : M.toBendTheory.move (Diffeo.refl D) A = B),
      (M.toBendTheory.map (Diffeo.refl D) hg).hom = eqToHom (congrArg M.toBendTheory.obj e) := by
    rintro A _ rfl hg
    rw [M.toBendTheory.map_of_isTrivial _ hr]
    rfl
  rw [← h1 hp ((M.toBendTheory.move_of_isTrivial _ hr _).trans hp)]
  exact congrArg Iso.hom (hT.towerBend_map (t := t) (g := .refl D)
    (fun x y h => congrArg Prod.fst h) (hP.trans (QuotientGroup.ker_mk' X).symm)
    (ρ := foldHom p q X)
    (by rw [Diffeo.loops_refl, MonoidHom.comp_id]; exact h.isOver hu) (h'.isOver hu)
    (fun hφ => (h.extends_iff hu hφ).trans (h'.extends_iff hu hφ).symm) _)

end Tower.IsOnFace

end FurtherProofs.FloerNaturality

end
