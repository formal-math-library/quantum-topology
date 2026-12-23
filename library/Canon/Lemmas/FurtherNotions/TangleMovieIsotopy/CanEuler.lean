/-
The Euler characteristic of a surface in a can.
-/
import Canon.Lemmas.BarNatan.DiskCob3.SaddleEuler
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Rim

/-!
# The Euler characteristic of a cobordism between tangles

A link cobordism that rests outside a disc is glued from the surface in the can over this disc and
from strips.  So the Euler characteristic of the surface in the can is the one of the link cobordism
plus half the number of the ends.

## Main result

* `FurtherNotions.Can.IsPartOf.two_mul_eulerCharacteristic`
-/

open Knot Set Filter Topology AlgebraicTopology
open Supplements.MarkedRegion (two_mul_eulerCharacteristic_of_isCurveWithEnds)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D K : Set (EuclideanSpace ℝ (Fin 2))}

/-- Strips over finitely many parts of open arcs have homology of finite type. -/
theorem exists_isHomologyFinite_strips {R : Type} [TopologicalSpace R] [DiscreteTopology R]
    [Finite R] {G : R × ℝ → L.carrier} (hG : IsOpenEmbedding G) {S : Set ℝ} (hS : Convex ℝ S)
    (hS' : S.Nonempty) : ∃ N, IsHomologyFinite ↥{p : EuclideanSpace ℝ (Fin 3) × ℝ |
      (∃ r, ∃ u ∈ S, (G (r, u)).1 = p.1) ∧ p.2 ∈ Icc (0 : ℝ) 1} N := by
  let φ : R × ↥(S ×ˢ Icc (0 : ℝ) 1) → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun q => ((G (q.1, q.2.1.1)).1, q.2.1.2)
  have hφ : IsEmbedding φ := ((IsEmbedding.subtypeVal.comp hG.isEmbedding).prodMap .id).comp
    ((Homeomorph.prodAssoc R ℝ ℝ).symm.isEmbedding.comp (IsEmbedding.id.prodMap .subtypeVal))
  have := (hS.prod (convex_Icc (0 : ℝ) 1)).contractibleSpace
    (hS'.prod ⟨0, by simp⟩)
  let e := (Finite.equivFin R).toHomeomorphOfDiscrete
  have h1 := ((isHomologyFinite_of_contractibleSpace (X := ↥(S ×ˢ Icc (0 : ℝ) 1))).fin_prod
    (Nat.card R)).1.of_homeomorph ((e.symm.prodCongr (.refl _)).trans hφ.toHomeomorph)
  refine ⟨_, h1.of_homeomorph (.setCongr ?_)⟩
  ext p
  constructor
  · rintro ⟨⟨r, q⟩, rfl⟩
    exact ⟨⟨r, q.1.1, q.2.1, rfl⟩, q.2.2⟩
  · rintro ⟨⟨r, u, hu, h⟩, hp⟩
    exact ⟨(r, ⟨(u, p.2), hu, hp⟩), Prod.ext h rfl⟩

/-- Two open sets with homology of finite type. -/
theorem exists_isHomologyFinite_of_subset_union {E : Type} [TopologicalSpace E] {X U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hX : X ⊆ U ∪ V) (fU : ∃ N, IsHomologyFinite ↥(X ∩ U) N)
    (fV : ∃ N, IsHomologyFinite ↥(X ∩ V) N) (fI : ∃ N, IsHomologyFinite ↥(X ∩ (U ∩ V)) N) :
    ∃ N, IsHomologyFinite X N := by
  have e : ∀ W : Set E, Nonempty (↥(X ∩ W) ≃ₜ ↥((Subtype.val : X → E) ⁻¹' W)) := fun W =>
    ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (.setCongr (Subtype.image_preimage_coe X W))).symm⟩
  obtain ⟨eU⟩ := e U
  obtain ⟨eV⟩ := e V
  obtain ⟨eI⟩ := e (U ∩ V)
  obtain ⟨N₁, h₁⟩ := fU
  obtain ⟨N₂, h₂⟩ := fV
  obtain ⟨N₃, h₃⟩ := fI
  exact ⟨_, (IsHomologyFinite.of_cover (N := N₁ + N₂ + N₃) _ _
    (by
      rw [(hU.preimage continuous_subtype_val).interior_eq,
        (hV.preimage continuous_subtype_val).interior_eq]
      exact eq_univ_of_forall fun x => hX x.2)
    ((h₁.mono (by omega)).of_homeomorph eU) ((h₂.mono (by omega)).of_homeomorph eV)
    ((h₃.mono (by omega)).of_homeomorph eI)).1⟩

/-- An open part of a set with homology of finite type. -/
theorem exists_isHomologyFinite_inter {E : Type} [TopologicalSpace E] {X U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hX : X ⊆ U ∪ V) (f : ∃ N, IsHomologyFinite X N)
    (fI : ∃ N, IsHomologyFinite ↥(X ∩ (U ∩ V)) N) : ∃ N, IsHomologyFinite ↥(X ∩ U) N := by
  have e : ∀ W : Set E, Nonempty (↥(X ∩ W) ≃ₜ ↥((Subtype.val : X → E) ⁻¹' W)) := fun W =>
    ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (.setCongr (Subtype.image_preimage_coe X W))).symm⟩
  obtain ⟨eU⟩ := e U
  obtain ⟨eI⟩ := e (U ∩ V)
  obtain ⟨N₁, h₁⟩ := f
  obtain ⟨N₃, h₃⟩ := fI
  exact ⟨_, (IsHomologyFinite.left_of_cover (N := N₁ + N₃) (U := Subtype.val ⁻¹' U)
    (V := Subtype.val ⁻¹' V)
    (by
      rw [(hU.preimage continuous_subtype_val).interior_eq,
        (hV.preimage continuous_subtype_val).interior_eq]
      exact eq_univ_of_forall fun x => hX x.2)
    (h₁.mono (by omega)) ((h₃.mono (by omega)).of_homeomorph eI)).of_homeomorph eU.symm⟩

/-- **The Euler characteristic of what a surface has over a disc**, if it rests elsewhere, differs
from that of the surface by a number that does not depend on the surface. -/
theorem CrossesRim.exists_eulerCharacteristic_eq_add (h : CrossesRim D L) (hD : IsClosed D)
    (hK : IsClosed K) (hKD : K ⊆ interior D) :
    ∃ c : ℤ, ∀ X : Set (EuclideanSpace ℝ (Fin 3) × ℝ),
      (∀ x ∉ vertCylinder K, ∀ t, (x, t) ∈ X ↔ x ∈ L.carrier ∧ t ∈ Icc (0 : ℝ) 1) →
      (∃ N, IsHomologyFinite X N) →
        eulerCharacteristic X = eulerCharacteristic ↥(X ∩ vertCylinder D ×ˢ univ) + c := by
  obtain ⟨G, hG, hG0, hGK, hp, hn⟩ := h.exists_arcs hD hK hKD
  have := (h.finite_rim hD).to_subtype
  have := (Knot.LinkCobordism.exists_isHomologyFinite_carrier L).1
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' (partOver D L \ range G)
  have hZ : IsClosed Z := (((((isClosed_vertCylinder hD).preimage continuous_subtype_val).sdiff
    hG.isOpen_range).isCompact).image continuous_subtype_val).isClosed
  let W : Set (EuclideanSpace ℝ (Fin 3)) := (vertCylinder K ∪ Z)ᶜ
  have hW : IsOpen (W ×ˢ univ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) :=
    ((isClosed_vertCylinder hK).union hZ).isOpen_compl.prod isOpen_univ
  have hI : IsOpen (vertCylinder (interior D) ×ˢ univ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) :=
    (isOpen_interior.preimage Diagram.contDiff_vertProj.continuous).prod isOpen_univ
  -- over `W` the disc has the inner halves of the arcs
  have hGW : ∀ r u, (G (r, u)).1 ∈ W := fun r u => by
    rintro (h1 | ⟨y, hy, h1⟩)
    · exact hGK _ h1
    · exact hy.2 ⟨_, Subtype.ext h1.symm⟩
  have hWG : ∀ x ∈ L.carrier, x ∈ vertCylinder D → x ∈ W → ∃ r, ∃ u ∈ Ici (0 : ℝ),
      (G (r, u)).1 = x := fun x hx hxD hxW => by
    obtain ⟨⟨r, u⟩, hr⟩ : (⟨x, hx⟩ : L.carrier) ∈ range G := by
      by_contra h1
      exact hxW (.inr ⟨⟨x, hx⟩, ⟨hxD, h1⟩, rfl⟩)
    exact ⟨r, u, not_lt.1 fun hu => hn r u hu (hr ▸ hxD), congrArg Subtype.val hr⟩
  have hGD : ∀ r, ∀ u ∈ Ici (0 : ℝ), (G (r, u)).1 ∈ vertCylinder D := fun r u hu => by
    rcases (mem_Ici.1 hu).eq_or_lt with rfl | hu
    · rw [hG0]
      exact hD.frontier_subset r.2
    · exact interior_subset (s := D) (hp r u hu)
  refine ⟨eulerCharacteristic ↥((L.carrier ∩ W) ×ˢ Icc (0 : ℝ) 1 :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ)) - eulerCharacteristic
      ↥{p : EuclideanSpace ℝ (Fin 3) × ℝ | (∃ r, ∃ u ∈ Ici (0 : ℝ), (G (r, u)).1 = p.1) ∧
        p.2 ∈ Icc (0 : ℝ) 1}, fun X hX fX => ?_⟩
  have hcov : X ⊆ vertCylinder (interior D) ×ˢ univ ∪ W ×ˢ univ := fun p hp' => by
    by_cases hpW : p.1 ∈ W
    · exact .inr ⟨hpW, trivial⟩
    refine .inl ⟨?_, trivial⟩
    rcases not_not.1 hpW with h1 | ⟨y, ⟨hyD, hyG⟩, h1⟩
    · exact hKD h1
    · by_contra h2
      exact hyG ⟨(⟨y, subset_closure hyD, h1 ▸ h2⟩, 0), hG0 _⟩
  have eXI : X ∩ (vertCylinder (interior D) ×ˢ univ ∩ W ×ˢ univ) =
      {p | (∃ r, ∃ u ∈ Ioi (0 : ℝ), (G (r, u)).1 = p.1) ∧ p.2 ∈ Icc (0 : ℝ) 1} := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hx, ⟨hxD, -⟩, hxW, -⟩
      obtain ⟨hxL, ht⟩ := (hX x (fun h1 => hxW (.inl h1)) t).1 hx
      obtain ⟨r, u, hu, hr⟩ := hWG x hxL (interior_subset (s := D) hxD) hxW
      refine ⟨⟨r, u, (mem_Ici.1 hu).lt_of_ne ?_, hr⟩, ht⟩
      rintro rfl
      rw [hG0] at hr
      exact disjoint_interior_frontier.notMem_of_mem_left hxD (hr ▸ r.2)
    · rintro ⟨⟨r, u, hu, rfl : _ = x⟩, ht⟩
      exact ⟨(hX _ (hGK _) t).2 ⟨(G _).2, ht⟩, ⟨hp r u hu, trivial⟩, hGW r u, trivial⟩
  have eXW : X ∩ W ×ˢ univ = (L.carrier ∩ W) ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hx, hxW, -⟩
      obtain ⟨hxL, ht⟩ := (hX x (fun h1 => hxW (.inl h1)) t).1 hx
      exact ⟨⟨hxL, hxW⟩, ht⟩
    · rintro ⟨⟨hxL, hxW⟩, ht⟩
      exact ⟨(hX x (fun h1 => hxW (.inl h1)) t).2 ⟨hxL, ht⟩, hxW, trivial⟩
  set A := X ∩ vertCylinder D ×ˢ univ
  have hsub : (vertCylinder (interior D) ×ˢ univ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆
      vertCylinder D ×ˢ univ := prod_mono_left fun _ hx => interior_subset (s := D) hx
  have eA : A ∩ vertCylinder (interior D) ×ˢ univ = X ∩ vertCylinder (interior D) ×ˢ univ := by
    rw [inter_assoc, inter_eq_self_of_subset_right hsub]
  have eAW : A ∩ W ×ˢ univ =
      {p | (∃ r, ∃ u ∈ Ici (0 : ℝ), (G (r, u)).1 = p.1) ∧ p.2 ∈ Icc (0 : ℝ) 1} := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hx, hxD, -⟩, hxW, -⟩
      obtain ⟨hxL, ht⟩ := (hX x (fun h1 => hxW (.inl h1)) t).1 hx
      exact ⟨hWG x hxL hxD hxW, ht⟩
    · rintro ⟨⟨r, u, hu, rfl : _ = x⟩, ht⟩
      exact ⟨⟨(hX _ (hGK _) t).2 ⟨(G _).2, ht⟩, hGD r u hu, trivial⟩, hGW r u, trivial⟩
  have eAI : A ∩ (vertCylinder (interior D) ×ˢ univ ∩ W ×ˢ univ) =
      X ∩ (vertCylinder (interior D) ×ˢ univ ∩ W ×ˢ univ) := by
    rw [← inter_assoc, eA, inter_assoc]
  have fXI := exists_isHomologyFinite_strips hG (convex_Ioi (0 : ℝ)) nonempty_Ioi
  have fAW := exists_isHomologyFinite_strips hG (convex_Ici (0 : ℝ)) nonempty_Ici
  rw [← eXI] at fXI
  rw [← eAW] at fAW
  have fU := exists_isHomologyFinite_inter hI hW hcov fX fXI
  have fA := exists_isHomologyFinite_of_subset_union hI hW (inter_subset_left.trans hcov)
    (eA ▸ fU) fAW (eAI ▸ fXI)
  obtain ⟨N₁, h₁⟩ := fX
  obtain ⟨N₂, h₂⟩ := fXI
  obtain ⟨N₃, h₃⟩ := fA
  have k₁ := eulerCharacteristic_eq_of_subset_union hI hW hcov (h₁.mono (Nat.le_add_right N₁ N₂))
    (h₂.mono (Nat.le_add_left N₂ N₁))
  have k₂ := eulerCharacteristic_eq_of_subset_union hI hW (inter_subset_left.trans hcov)
    (h₃.mono (Nat.le_add_right N₃ N₂)) (eAI ▸ h₂.mono (Nat.le_add_left N₂ N₃))
  rw [eA, eAI] at k₂
  rw [k₁, k₂, eXW, eAW]
  ring

/-- Over a disc the product of a link with the times has the Euler characteristic of a tangle, which
is half the number of the ends. -/
theorem CrossesRim.two_mul_eulerCharacteristic_cylinder (h : CrossesRim D L) (hD : IsClosed D) :
    2 * eulerCharacteristic ↥((LinkCobordism.cylinder L).surface ∩ vertCylinder D ×ˢ univ) =
      (rim D L).ncard := by
  have := (Knot.LinkCobordism.exists_isHomologyFinite_carrier L).1
  have : CompactSpace (partOver D L) := isCompact_iff_compactSpace.1
    ((isClosed_vertCylinder hD).preimage continuous_subtype_val).isCompact
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨⟨N, hN⟩, h2⟩ := two_mul_eulerCharacteristic_of_isCurveWithEnds (h.isCurveWithEnds hD)
  have he : IsEmbedding (Prod.map (fun x : partOver D L => x.1.1) (fun t : Icc (0 : ℝ) 1 => t.1)) :=
    (IsEmbedding.subtypeVal.comp .subtypeVal).prodMap .subtypeVal
  have h3 : range (Prod.map (fun x : partOver D L => x.1.1) fun t : Icc (0 : ℝ) 1 => t.1) =
      (LinkCobordism.cylinder L).surface ∩ vertCylinder D ×ˢ univ := by
    ext p
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩
      exact ⟨⟨x.1.2, t.2⟩, x.2, trivial⟩
    · rintro ⟨⟨hp, ht⟩, hpD, -⟩
      exact ⟨(⟨⟨p.1, hp⟩, hpD⟩, ⟨p.2, ht⟩), rfl⟩
  rw [← h3, ← eulerCharacteristic_eq_of_homeomorph he.toHomeomorph,
    (hN.prod_of_contractibleSpace (Y := Icc (0 : ℝ) 1)).2, h2, ← ncard_image_of_injective _
      Subtype.val_injective, Subtype.image_preimage_coe, inter_eq_self_of_subset_right]
  exact fun x hx => hD.frontier_subset hx

/-- **The surface in a can**: twice its Euler characteristic is twice the one of the link cobordism
which has this part over the disc and rests elsewhere, plus the number of the ends. -/
theorem Can.IsPartOf.two_mul_eulerCharacteristic {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁} (hD : IsClosed D)
    {C : Can D L₀ L₁} {S : LinkCobordism L₀ L₁} (h : C.IsPartOf S) :
    2 * eulerCharacteristic C.carrier =
      2 * eulerCharacteristic S.surface + (rim D L₀).ncard := by
  obtain ⟨K, hKD, hK, hS⟩ := h.exists_isCompact
  obtain ⟨c, hc⟩ := C.ends'.exists_eulerCharacteristic_eq_add hD hK.isClosed hKD
  have h1 := hc S.surface (fun x hx t => and_congr_left fun _ => hS x hx t)
    S.exists_isHomologyFinite_surface
  have h2 := hc (LinkCobordism.cylinder L₀).surface (fun x _ t => Iff.rfl)
    (LinkCobordism.cylinder L₀).exists_isHomologyFinite_surface
  have h3 := C.ends'.two_mul_eulerCharacteristic_cylinder hD
  have h4 : eulerCharacteristic (LinkCobordism.cylinder L₀).surface = 0 :=
    LinkCobordism.eulerCharacteristic_of_traced _ (fun _ => L₀)
      (fun i => (L₀.contDiff i).comp contDiff_snd) fun t _ x => Iff.rfl
  have h5 : S.surface ∩ vertCylinder D ×ˢ univ = C.carrier := by
    rw [← h.1]
    ext p
    exact ⟨fun hp => ⟨hp.1.1, hp.2.1, hp.1.2⟩, fun hp => ⟨⟨hp.1, hp.2.2⟩, hp.2.1, trivial⟩⟩
  rw [h5] at h1
  omega

end FurtherNotions
