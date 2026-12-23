/-
Insertions in the middle of tubes in a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NeckForm
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PolarPoints

/-!
# Insertions in tubes

A neck around a surface of genus two is the product of the line and a framed three-manifold `N`.
Parallel copies of the surface in the neck may be moved, so that each of them lies in the middle
slice of a tube which is a part of the neck.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder K Φ f`: the neck `K` is the product of the line
  and the framed three-manifold `N`.
* `FurtherProofs.PropertyP.Place.IsInTube Φ e p`: the surface of `p` lies in the middle of a tube.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_isCylinder`: necks of genus two are such products.
* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.number_allPlaces_eq`: copies of the surface are
  moved into tubes.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Function Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Lists

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {J : Type} {A B : J → List (Place X)}
  {U : J → Set X} {L : List J} {l : List (Place X)}

/-- Surfaces in disjoint parts are disjoint. -/
theorem isSeparated_flatMap_append (hU : Pairwise (Disjoint on U))
    (hA : ∀ j, IsSeparated (A j) ∧ ∀ p ∈ A j, p.zeros ⊆ U j) (hL : L.Nodup) (hl : IsSeparated l)
    (hlU : ∀ p ∈ l, ∀ j ∈ L, Disjoint p.zeros (U j)) : IsSeparated (L.flatMap A ++ l) := by
  refine List.pairwise_append.2 ⟨List.pairwise_flatMap.2 ⟨fun j _ => (hA j).1,
    hL.imp fun hij p hp p' hp' => (hU hij).mono ((hA _).2 p hp) ((hA _).2 p' hp')⟩, hl,
    fun p hp p' hp' => ?_⟩
  obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.1 hp
  exact ((hlU p' hp' j hj).mono_right ((hA j).2 p hpj)).symm

/-- Lists of surfaces in disjoint parts are replaced one after the other, if the order does not
matter. -/
theorem apply_flatMap_congr {β : Type*} {n : List (Place X) → β}
    (hn : ∀ {l l' : List (Place X)}, IsSeparated l → l.Perm l' → n l = n l')
    (hU : Pairwise (Disjoint on U)) (hA : ∀ j, IsSeparated (A j) ∧ ∀ p ∈ A j, p.zeros ⊆ U j)
    (hB : ∀ j, IsSeparated (B j) ∧ ∀ p ∈ B j, p.zeros ⊆ U j)
    (h : ∀ j (l : List (Place X)), IsSeparated l → (∀ p ∈ l, Disjoint p.zeros (U j)) →
      n (A j ++ l) = n (B j ++ l)) (hL : L.Nodup) (hl : IsSeparated l)
    (hlU : ∀ p ∈ l, ∀ j ∈ L, Disjoint p.zeros (U j)) :
    n (L.flatMap A ++ l) = n (L.flatMap B ++ l) := by
  induction L generalizing l with
  | nil => rfl
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.nodup_cons.1 hL
    have h1 : ∀ {C : J → List (Place X)}, (∀ j, IsSeparated (C j) ∧ ∀ p ∈ C j,
        p.zeros ⊆ U j) → ∀ i ∈ L, ∀ p ∈ C j, Disjoint p.zeros (U i) := fun {C} hC i hi p hp =>
      (hU (ne_of_mem_of_not_mem hi hj).symm).mono_left ((hC j).2 p hp)
    have h2 : ∀ p ∈ l, ∀ i ∈ L, Disjoint p.zeros (U i) := fun p hp i hi =>
      hlU p hp i (List.mem_cons_of_mem _ hi)
    have h3 := isSeparated_flatMap_append hU hB (L := [j]) (List.nodup_singleton j) hl
      fun p hp i hi => hlU p hp i (List.mem_cons.2 (.inl (List.mem_singleton.1 hi)))
    rw [List.flatMap_singleton] at h3
    have h4 : ∀ p ∈ B j ++ l, ∀ i ∈ L, Disjoint p.zeros (U i) := fun p hp i hi =>
      (List.mem_append.1 hp).elim (h1 hB i hi p) fun hp => h2 p hp i hi
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
      h j _ (isSeparated_flatMap_append hU hA hL hl h2) fun p hp => ?_,
      ← hn (isSeparated_flatMap_append hU hA hL h3 h4) (List.perm_append_comm_assoc _ _ _),
      ih hL h3 h4,
      hn (isSeparated_flatMap_append hU hB hL h3 h4) (List.perm_append_comm_assoc _ _ _)]
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, hi, hpi⟩ := List.mem_flatMap.1 hp
      exact (hU (ne_of_mem_of_not_mem hi hj)).mono_left ((hA i).2 p hpi)
    · exact hlU p hp j List.mem_cons_self

end Lists

variable {N : Type} {K : SurfaceNeck} {Φ : ℝ × N → K.piece} {X : Piece (Fin 2 → ℤˣ) pairTwist}

variable (Φ) in
/-- The surface of the place `p` lies in the middle slice of a tube in the neck `e`.  The time `t`
of the tube is the time `g t` of the neck. -/
def Place.IsInTube (e : K.piece → X) (p : Place X) : Prop :=
  ∃ (g : ℝ → ℝ) (d : ℝ), HasStrictDerivAt g d 0 ∧ 0 < d ∧
    p.region = (fun p : ℝ × N => e (Φ (g p.1, p.2))) '' {p | p.1 ∈ Ioo (-1) 1} ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, p.toFun (e (Φ (g t, y))) = conj (K.plane (Φ (t, y))) + 1

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

namespace SurfaceNeck

variable (K Φ f) in
/-- **The neck is the product of the line and the framed three-manifold** `N`, with the coordinates
`Φ`.  The time of the product is a function of the radius of the neck. -/
structure IsCylinder : Prop where
  isCylinderMap : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Φ
  surjective : Surjective Φ
  exists_matrix (p : ℝ × N) : ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ p (cylinderFrame f i p) =
      ∑ j, A i j • K.piece.frame j (Φ p)
  exists_plane_eq : ∃ (c : ℝ) (θ : N → ℂ), c ≠ 0 ∧ (∀ y, ‖θ y‖ = 1) ∧
    ∀ p, K.plane (Φ p) = neckRadius (c * p.1) * θ p.2

namespace IsCylinder

variable (h : K.IsCylinder Φ f)

include h

/-- The map to the plane in the coordinates of the product. -/
theorem exists_conj_plane_eq : ∃ (c : ℝ) (ξ : N → Circle), c ≠ 0 ∧
    (∀ p, conj (K.plane (Φ p)) = neckRadius (c * p.1) * ξ p.2) ∧
    ∀ p, conj (K.plane (Φ p)) + 1 = 0 ↔ p.1 = 0 ∧ (ξ p.2 : ℂ) = -1 := by
  obtain ⟨c, θ, hc, hθ, hΦθ⟩ := h.exists_plane_eq
  let ξ : N → Circle := fun y =>
    ⟨conj (θ y), mem_sphere_zero_iff_norm.2 ((Complex.norm_conj _).trans (hθ y))⟩
  have h1 : ∀ p, conj (K.plane (Φ p)) = neckRadius (c * p.1) * ξ p.2 := fun p => by
    rw [hΦθ, map_mul, Complex.conj_ofReal]
  refine ⟨c, ξ, hc, h1, fun p => ?_⟩
  have h2 := neckRadius_mul_eq_neg_iff (s := c * p.1) (t := 0) (ξ := ξ p.2)
  rwa [neckRadius_zero, Complex.ofReal_one, ← add_eq_zero_iff_eq_neg, ← h1, mul_eq_zero,
    or_iff_right hc] at h2

variable [IsManifold (𝓡 3) ∞ N]

/-- A surface in a tube is a fibre of the neck. -/
theorem exists_isPoint {e : K.piece → X} (he : Piece.IsPart e) {P : Place X}
    (hP : P.IsInTube Φ e) : ∃ r ∈ Ioo (Real.exp (-1)) (Real.exp 1),
      P.IsPoint (extend e (fun x => conj (K.plane x)) 0) (e '' univ) (-r : ℝ) := by
  obtain ⟨c, ξ, hc, hK, -⟩ := h.exists_conj_plane_eq
  obtain ⟨g, d, hg, hd, hr, hP⟩ := hP
  have h1 : IsOpenMap fun p => e (Φ p) := he.isOpenEmbedding.isOpenMap.comp
    (IsLocalDiffeomorph.isOpenMap fun p => h.isCylinderMap.isLocalDiffeomorphAt isOpen_univ p
      trivial)
  have h2 := Place.isPoint_of_neckRadius (s := 1) (k := c) (ξ := ξ)
    (c := extend e (fun x => conj (K.plane x)) 0) h1 one_ne_zero
    (fun p => (he.injective.extend_apply _ _ _).trans ((hK p).trans (one_mul _).symm)) hg
    (by
      refine (show 0 < c ^ 2 * d by positivity).trans_eq ?_
      simp
      ring) (Ioo_mem_nhds neg_one_lt_zero one_pos) hr
    fun t ht y => (hP t ht y).trans (by simp [hK])
  refine ⟨neckRadius (c * g 0), neckRadius_mem _, ?_⟩
  have h3 : (range fun p => e (Φ p)) = e '' univ :=
    (h.surjective.range_comp e).trans image_univ.symm
  rwa [one_mul, ← Complex.ofReal_neg, h3] at h2

/-- **Copies of the surface in several necks** may be moved into tubes in these necks. -/
theorem number_allPlaces_eq {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {J : Type} [Fintype J] {e : J → K.piece → X.toPiece}
    (he : ∀ j, Piece.IsPart (e j)) (hd : Pairwise (Disjoint on fun j => range (e j)))
    {P : J → List (Place X.toPiece)} (hP : ∀ j, IsSeparated (P j) ∧ ∀ p ∈ P j, p.IsInTube Φ (e j))
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hle : ∀ p ∈ l, ∀ j, Disjoint p.zeros (range (e j))) :
    n X (K.allPlaces he (fun j => (P j).length) ++ l) =
      n X (Finset.univ.toList.flatMap P ++ l) := by
  have h1 : ∀ j, ∀ p ∈ P j, ∃ r ∈ Ioo (Real.exp (-1)) (Real.exp 1),
      p.IsPoint (extend (e j) (fun x => conj (K.plane x)) 0) (e j '' univ) (-r : ℝ) := fun j p hp =>
    h.exists_isPoint (he j) ((hP j).2 p hp)
  refine apply_flatMap_congr (hn.perm hX) hd (fun j => ⟨isSeparated_places _ _, fun p hp =>
    zeros_subset_of_mem_places _ hp⟩) (fun j => ⟨(hP j).1, fun p hp => ?_⟩) (fun j l hl hlj =>
      number_places_of_isPoint hn hX (he j) (h1 j) (hP j).1 hl hlj) (Finset.nodup_toList _) hl
        fun p hp j _ => hle p hp j
  obtain ⟨r, -, h⟩ := h1 j p hp
  rw [h.zeros_eq]
  exact fun x hx => image_subset_range _ _ hx.1

end IsCylinder

/-- **Necks of genus two** are products of the line and one framed three-manifold. -/
theorem exists_isCylinder {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R]
    [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] (o : Manifold.Orientation 𝓘(ℝ, ℂ) R)
    (hR : Surface.IsOfType R 2 0 0) {up low : ℂ → R} {α : Fin 2 → C(R, Circle)}
    {n : Fin 3 → R → ℝ} {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x}
    (h : IsFramedDoubleTorus up low α n u) (K : SurfaceNeck) (hK : K.complexity = 2) :
    ∃ Φ : ℝ × (circleProductRoots α 0).Cover → K.piece,
      K.IsCylinder Φ ((circleProductRoots α 0).liftFrame (circleProductFrame n u)) ∧
        K.IsStandard Φ := by
  obtain ⟨Φ, c, d, v, hc, h1, h2, h3, -, h4, h5, h6⟩ := K.exists_isCylinderMap o hR h hK
  refine ⟨Φ, ⟨h1, h2, h3, c, fun y => (((circleProductRoots α 0).proj y).1⁻¹ : Circle) *
    v ((circleProductRoots α 0).proj y).2, ?_, fun y => ?_, fun p => ?_⟩, h5⟩
  · rcases hc with rfl | rfl <;> norm_num
  · rw [norm_mul, h4, Circle.norm_coe, mul_one]
  · rw [plane, h6, mul_assoc]

end SurfaceNeck

end FurtherProofs.PropertyP
