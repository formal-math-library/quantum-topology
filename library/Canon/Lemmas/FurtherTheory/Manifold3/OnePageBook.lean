/-
The thickened one-holed torus with an annulus around its side.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.BandedSide
import Canon.Lemmas.FurtherTheory.Manifold3.HandlebodyLoops
import Canon.Lemmas.FurtherTheory.Manifold3.HoledTorusEuler
import Canon.Lemmas.FurtherTheory.Manifold3.ModelPairs
import Canon.Lemmas.FurtherTheory.Manifold3.SquareCollar

/-!
# The one-holed torus as a page

With its two ends and an annulus around its side for `P`, the thickened one-holed torus is a book
with one page: an interval bundle and a solid torus, with a product region between them.  It is no
interval bundle itself, as `P` has three components.

## Main results

* `FurtherTheory.sideBand_pair`.
* `FurtherTheory.exists_book_sideBand`.
* `FurtherTheory.not_isFibredSubmanifold_sideBand`.
* `FurtherTheory.exists_loop_torusBlock`.
-/

open Set Metric Topology TopManifold Manifold3 Manifold3.CharacteristicPairExamples
open scoped unitInterval

namespace FurtherTheory

/-- The annulus around the side of the thickened one-holed torus. -/
def sideBand : Set TorusBlock :=
  {p | (p.1.1.1 : ℂ).re ≤ 0 ∧ (p.1.1.2 : ℂ).re ≤ 0 ∧ |(p.2 : ℝ) - 1 / 2| ≤ 1 / 4}

theorem disjoint_ends_sideBand : Disjoint (ends HoledTorus.Surface) sideBand := by
  refine disjoint_left.2 fun p hp hpD => ?_
  have h := abs_le.1 hpD.2.2
  rcases hp with hp | hp <;> rw [hp] at h <;> norm_num at h

theorem isClosed_sideBand : IsClosed sideBand := by
  have h1 : Continuous fun p : TorusBlock => (p.1.1.1 : ℂ).re := by fun_prop
  have h2 : Continuous fun p : TorusBlock => (p.1.1.2 : ℂ).re := by fun_prop
  have h3 : Continuous fun p : TorusBlock => |(p.2 : ℝ) - 1 / 2| := by fun_prop
  exact (isClosed_le h1 continuous_const).inter
    ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const))

/-- Two disjoint closed parts that are injective on fundamental groups have such a union. -/
theorem isPi1Injective_union {M : Type*} [TopologicalSpace M] {A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hd : Disjoint A B) (h1 : IsPi1Injective A) (h2 : IsPi1Injective B) :
    IsPi1Injective (A ∪ B) := by
  refine isPi1Injective_of_forall_exists_extension fun d hdc hb => ?_
  have hr : IsPreconnected (range fun z : Circle => d (Circle.toClosedBall z)) :=
    isPreconnected_range (by fun_prop)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hr A B hA hB
    (range_subset_iff.2 fun z => hb _ (Circle.norm_coe z))
    (by rw [hd.inter_eq, inter_empty]) with h | h
  · obtain ⟨g, hg, hgA, hgd⟩ := h1.exists_extension d hdc fun z hz => h ⟨Circle.ofNormOne z hz, rfl⟩
    exact ⟨g, hg, hgA.trans subset_union_left, hgd⟩
  · obtain ⟨g, hg, hgB, hgd⟩ := h2.exists_extension d hdc fun z hz => h ⟨Circle.ofNormOne z hz, rfl⟩
    exact ⟨g, hg, hgB.trans subset_union_right, hgd⟩

/-- A collar of the side of the one-holed torus, with the side in coordinates. -/
theorem exists_collar_side : ∃ κ : Circle × I → HoledTorus.Surface, Continuous κ ∧
    Function.Injective κ ∧ IsOpen (κ '' {q | q.2 ≠ 1}) ∧
    (∀ x : HoledTorus.Surface, ((x.1.1 : ℂ).re ≤ 0 ∧ (x.1.2 : ℂ).re ≤ 0) ↔ ∃ z, κ (z, 0) = x) ∧
    ∀ (r : I) (d : closedBall (0 : ℂ) 1 → HoledTorus.Surface) (ζ : Circle → Circle), Continuous d →
      Continuous ζ → (∀ z, d (Circle.toClosedBall z) = κ (ζ z, r)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z := by
  obtain ⟨κ, hκ, hinj, hsin, hr, hdisc⟩ := exists_square_collar
  refine ⟨κ, hκ, hinj, ?_, fun x => ⟨fun h => ?_, ?_⟩, hdisc⟩
  · have e : κ '' {q | q.2 ≠ 1} = {x | max (x.1.1 : ℂ).re (x.1.2 : ℂ).re < √3 / 2} := by
      have h1 : Real.sin ((1 : I) * (Real.pi / 3)) = √3 / 2 := by
        rw [Icc.coe_one, one_mul, Real.sin_pi_div_three]
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [mem_ofPred_eq, hsin, ← h1]
        exact (sin_third_lt_iff _ _).2 (unitInterval.lt_one_iff_ne_one.2 hq)
      · intro hx
        obtain ⟨q, rfl⟩ := hr x (le_of_lt hx)
        rw [mem_ofPred_eq, hsin, ← h1] at hx
        exact ⟨q, unitInterval.lt_one_iff_ne_one.1 ((sin_third_lt_iff _ _).1 hx), rfl⟩
    rw [e]
    exact isOpen_lt (by fun_prop) continuous_const
  · have h1 := max_le h.1 h.2
    obtain ⟨q, rfl⟩ := hr x (h1.trans (by positivity))
    have h2 : q.2 = 0 := le_antisymm (not_lt.1 fun h => by
      have h3 := (sin_third_lt_iff 0 q.2).2 h
      rw [← hsin, Icc.coe_zero, zero_mul, Real.sin_zero] at h3
      exact h3.not_ge h1) unitInterval.nonneg'
    exact ⟨q.1, congrArg κ (Prod.ext rfl h2.symm)⟩
  · rintro ⟨z, rfl⟩
    refine max_le_iff.1 ((hsin _).trans_le ?_)
    simp

/-- **The side band** is an annulus in the boundary, injective on fundamental groups. -/
theorem sideBand_annulus : sideBand ⊆ boundary 3 TorusBlock ∧ IsTopologicalManifold 2 ↥sideBand ∧
    IsConnected sideBand ∧ IsPi1Injective sideBand := by
  obtain ⟨κ, hκ, hinj, hopen, hside, hdisc⟩ := exists_collar_side
  have hmem : ∀ s : I, 1 / 4 + (s : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  let j : Circle × I → TorusBlock := fun q => (κ (q.1, 0), ⟨_, hmem q.2⟩)
  have hj : Continuous j := by fun_prop
  have hji : Function.Injective j := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : 1 / 4 + (p.2 : ℝ) / 2 = 1 / 4 + q.2 / 2 := congrArg Subtype.val h2
    exact Prod.ext (Prod.mk.inj (hinj h1)).1 (Subtype.ext (by linarith))
  have he := (hj.isClosedEmbedding hji).isEmbedding
  have hr : range j = sideBand := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      have h := (hside _).2 ⟨q.1, rfl⟩
      refine ⟨h.1, h.2, abs_le.2 ⟨?_, ?_⟩⟩
      · show -(1 / 4) ≤ 1 / 4 + (q.2 : ℝ) / 2 - 1 / 2
        linarith [q.2.2.1]
      · show 1 / 4 + (q.2 : ℝ) / 2 - 1 / 2 ≤ 1 / 4
        linarith [q.2.2.2]
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨z, hz⟩ := (hside p.1).1 ⟨h1, h2⟩
      have h3 := abs_le.1 h3
      refine ⟨(z, ⟨2 * p.2 - 1 / 2, by linarith, by linarith⟩), Prod.ext hz (Subtype.ext ?_)⟩
      show 1 / 4 + (2 * (p.2 : ℝ) - 1 / 2) / 2 = p.2
      ring
  have hb : sideBand ⊆ boundary 3 TorusBlock := fun p hp => by
    have h := HoledTorus.isTopologicalManifold_surface.boundary_prod_unitInterval
    change boundary 3 TorusBlock = _ at h
    obtain ⟨z, hz⟩ := (hside p.1).1 ⟨hp.1, hp.2.1⟩
    exact h ▸ Or.inl (hz ▸ mem_boundary_collar hκ hinj hopen z)
  refine ⟨hb, hr ▸ (isTopologicalManifold_circle.prod_one
    isTopologicalManifold_unitInterval).of_homeomorph he.toHomeomorph,
    hr ▸ isConnected_range hj, ?_⟩
  refine isPi1Injective_of_forall_exists_extension fun d hd hdb => ?_
  choose p hp using fun z : Circle =>
    hr.symm.subset (hdb (Circle.toClosedBall z) (Circle.norm_coe z))
  have hpc : Continuous p := he.continuous_iff.2 (by
    rw [show j ∘ p = fun z => d (Circle.toClosedBall z) from funext hp]
    fun_prop)
  obtain ⟨Z, hZ, hZp⟩ := hdisc 0 (fun x => (d x).1) (fun z => (p z).1) (by fun_prop) (by fun_prop)
    fun z => (congrArg Prod.fst (hp z)).symm
  let s : closedBall (0 : ℂ) 1 → I := fun x => projIcc 0 1 zero_le_one (2 * ((d x).2 : ℝ) - 1 / 2)
  have hs : Continuous s := continuous_projIcc.comp (by fun_prop)
  refine ⟨fun x => j (Z x, s x), by fun_prop, ?_, fun z hz => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hr.subset ⟨_, rfl⟩
  · obtain ⟨u, rfl⟩ : ∃ u, Circle.toClosedBall u = z :=
      ⟨Circle.ofNormOne z hz, Circle.toClosedBall_ofNormOne z hz⟩
    rw [← hp u]
    refine congrArg j (Prod.ext (hZp u) ?_)
    have h1 : 2 * ((d (Circle.toClosedBall u)).2 : ℝ) - 1 / 2 = (p u).2 := by
      rw [← hp u]
      show 2 * (1 / 4 + ((p u).2 : ℝ) / 2) - 1 / 2 = (p u).2
      ring
    show projIcc 0 1 zero_le_one (2 * ((d (Circle.toClosedBall u)).2 : ℝ) - 1 / 2) = (p u).2
    rw [h1, projIcc_val]

/-- **The two ends and the annulus around the side** satisfy all the conditions on an incompressible
pair. -/
theorem sideBand_pair : IsIncompressiblePair (ends HoledTorus.Surface ∪ sideBand) := by
  have := HoledTorus.compactSpace_surface
  obtain ⟨h1, h2, h3, h4⟩ := holedTorus_ends
  obtain ⟨h5, h6, -, h7⟩ := sideBand_annulus
  exact holedTorus_pair (h1.union isClosed_sideBand) (union_subset h2 h5)
    (isTopologicalManifold_union_of_disjoint h1 isClosed_sideBand disjoint_ends_sideBand h3 h6)
    (isPi1Injective_union h1 isClosed_sideBand disjoint_ends_sideBand h4 h7)

/-- **The page and the binding.** -/
theorem exists_book_sideBand : ∃ B, IsFibredSubmanifold (ends HoledTorus.Surface ∪ sideBand) B ∧
    B ∪ ⋃₀ {R | IsProductRegion (ends HoledTorus.Surface ∪ sideBand) B R} = univ := by
  have := HoledTorus.compactSpace_surface
  have := connectedSpace_holedTorus
  obtain ⟨κ, hκ, hinj, hopen, hside, hdisc⟩ := exists_collar_side
  refine exists_book HoledTorus.isTopologicalManifold_surface hκ hinj hopen hdisc
    isClosed_sideBand disjoint_ends_sideBand (fun p hp => (hside _).1 ⟨hp.1, hp.2.1⟩) ?_
  rintro z z' r t ⟨h1, h2, h3⟩
  obtain ⟨w, hw⟩ := (hside _).1 ⟨h1, h2⟩
  obtain rfl : 0 = r := congrArg Prod.snd (hinj hw)
  have h := (hside _).2 ⟨z', rfl⟩
  exact ⟨h.1, h.2, h3⟩

/-- The ends of a connected interval bundle have at most two components. -/
theorem not_isIntervalBundlePiece_of_separation {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] {A B D : Set M} (hA : IsClosed A) (hB : IsClosed B) (hD : IsClosed D)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D) (hA' : A.Nonempty)
    (hB' : B.Nonempty) (hD' : IsConnected D) : ¬ IsIntervalBundlePiece (A ∪ B ∪ D) univ := by
  rintro ⟨τ, h, hτ, -, -, hcl, h1, hinj, hr⟩
  have hinv : ∀ x, τ (τ x) = x := fun x => by
    have h2 : h (τ x, 0) = h (x, 0) := ((hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
    rcases ((hinj _ _ _ _).1 h2).2 with h3 | ⟨-, h3⟩
    exacts [(congrArg τ h3).trans h3, h3.symm]
  -- the part of the ends that lies in `D` or opposite to it
  let K : Set ↥(univ ∩ (A ∪ B ∪ D)) := {x | (x : M) ∈ D ∨ (τ x : M) ∈ D}
  have hK : IsClosed K := (hD.preimage continuous_subtype_val).union
    (hD.preimage (continuous_subtype_val.comp hτ))
  have hout : ∀ x : ↥(univ ∩ (A ∪ B ∪ D)), (x : M) ∉ D ↔ (x : M) ∈ A ∪ B := fun x =>
    ⟨x.2.2.resolve_right, fun h2 h3 => h2.elim (fun h4 => disjoint_left.1 hAD h4 h3)
      fun h4 => disjoint_left.1 hBD h4 h3⟩
  have hK' : IsClosed Kᶜ := by
    have e : Kᶜ = {x : ↥(univ ∩ (A ∪ B ∪ D)) | (x : M) ∈ A ∪ B ∧ (τ x : M) ∈ A ∪ B} := by
      ext x
      exact not_or.trans (and_congr (hout x) (hout (τ x)))
    rw [e]
    exact ((hA.union hB).preimage continuous_subtype_val).inter
      ((hA.union hB).preimage (continuous_subtype_val.comp hτ))
  have hτK : ∀ x ∈ K, τ x ∈ K := fun x hx => hx.symm.imp id fun h2 => by rwa [hinv]
  obtain ⟨d, hd⟩ := hD'.nonempty
  have hall : ∀ x, x ∈ K := fun x => by
    by_contra hx
    obtain ⟨y, -, ⟨⟨u, s⟩, hu, rfl⟩, ⟨v, t⟩, hv, hvu⟩ := isPreconnected_closed_iff.1
      (isPreconnected_univ (α := M)) _ _ (hcl _ (hK.prod isClosed_univ))
      (hcl _ (hK'.prod isClosed_univ)) (fun y _ => by
        obtain ⟨⟨u, s⟩, rfl⟩ := hr.superset (mem_univ y)
        by_cases hu : u ∈ K
        exacts [Or.inl ⟨(u, s), ⟨hu, trivial⟩, rfl⟩, Or.inr ⟨(u, s), ⟨hu, trivial⟩, rfl⟩])
      ⟨d, trivial, (⟨d, trivial, Or.inr hd⟩, 1), ⟨Or.inl hd, trivial⟩, h1 _⟩
      ⟨x, trivial, (x, 1), ⟨hx, trivial⟩, h1 x⟩
    rcases ((hinj _ _ _ _).1 hvu).2 with h2 | ⟨-, h2⟩
    · exact hv.1 (h2 ▸ hu.1)
    · exact hv.1 (hinv v ▸ hτK _ (h2 ▸ hu.1))
  -- so a connected set meets both `A` and `B` without meeting anything in between
  have hDc : IsPreconnected (Subtype.val ⁻¹' D : Set ↥(univ ∩ (A ∪ B ∪ D))) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset fun x hx =>
      ⟨⟨x, trivial, Or.inr hx⟩, rfl⟩]
    exact hD'.isPreconnected
  have hopp : ∀ x ∈ A ∪ B, x ∈ (fun y => (τ y : M)) '' (Subtype.val ⁻¹' D) := fun x hx => by
    have h2 := hall ⟨x, trivial, Or.inl hx⟩
    refine ⟨τ ⟨x, trivial, Or.inl hx⟩, h2.resolve_left ((hout _).2 hx), ?_⟩
    show ((τ (τ _) : ↥(univ ∩ (A ∪ B ∪ D))) : M) = x
    rw [hinv]
  have himg := hDc.image (fun y => (τ y : M)) (continuous_subtype_val.comp hτ).continuousOn
  obtain ⟨a, ha⟩ := hA'
  obtain ⟨b, hb⟩ := hB'
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 himg A (B ∪ D) hA (hB.union hD) (by
    rintro _ ⟨y, -, rfl⟩
    exact or_assoc.1 (τ y).2.2) ⟨a, hopp a (Or.inl ha), ha⟩ ⟨b, hopp b (Or.inr hb), Or.inl hb⟩
  exact hy'.elim (disjoint_left.1 hAB hy) (disjoint_left.1 hAD hy)

/-- **The book is no piece itself.** -/
theorem not_isFibredSubmanifold_sideBand :
    ¬ IsFibredSubmanifold (ends HoledTorus.Surface ∪ sideBand) univ := fun h => by
  have := connectedSpace_holedTorus
  rcases isPiece_univ h with h1 | ⟨S, -⟩
  · have hc : ∀ t : I, IsClosed {p : TorusBlock | p.2 = t} := fun t =>
      isClosed_eq continuous_snd continuous_const
    have hd := disjoint_ends_sideBand
    have x := Classical.arbitrary HoledTorus.Surface
    refine not_isIntervalBundlePiece_of_separation (hc 0) (hc 1) isClosed_sideBand
      (disjoint_left.2 fun p h2 h3 => zero_ne_one (h2.symm.trans h3))
      (disjoint_left.2 fun p h2 h3 => disjoint_left.1 hd (Or.inl h2) h3)
      (disjoint_left.2 fun p h2 h3 => disjoint_left.1 hd (Or.inr h2) h3) ⟨(x, 0), rfl⟩ ⟨(x, 1), rfl⟩
      sideBand_annulus.2.2.1 h1
  · exact isEmpty_seifertFibration_holedTorus.false (S.map (Homeomorph.Set.univ _))

/-- The boundary of a thickened connected surface with boundary is connected. -/
theorem isPreconnected_boundary_thickened {F : Type} [TopologicalSpace F] [ConnectedSpace F]
    (hF : IsTopologicalManifold 2 F) (hb : (boundary 2 F).Nonempty) :
    IsPreconnected (boundary 3 (F × I)) := by
  have h := hF.boundary_prod_unitInterval
  change boundary 3 (F × I) = _ at h
  obtain ⟨b, hb⟩ := hb
  let T : I → Set (F × I) := fun t => range fun x => (x, t)
  let V : F → Set (F × I) := fun x => range fun t => (x, t)
  have hT : ∀ t, IsPreconnected (T t) := fun t => isPreconnected_range (by fun_prop)
  have hV : ∀ x, IsPreconnected (V x) := fun x => isPreconnected_range (by fun_prop)
  have hTV : ∀ x, IsPreconnected (T 1 ∪ V x) := fun x =>
    (hT 1).union (x, 1) ⟨x, rfl⟩ ⟨1, rfl⟩ (hV x)
  rw [h]
  have hT1 : T 1 ⊆ {p | p.1 ∈ boundary 2 F ∨ p.2 = 0 ∨ p.2 = 1} := by
    rintro _ ⟨y, rfl⟩
    exact Or.inr (Or.inr rfl)
  have hVb : ∀ x ∈ boundary 2 F, V x ⊆ {p | p.1 ∈ boundary 2 F ∨ p.2 = 0 ∨ p.2 = 1} := by
    rintro x hx _ ⟨s, rfl⟩
    exact Or.inl hx
  refine isPreconnected_of_forall (b, 1) ?_
  rintro ⟨x, t⟩ (hx | hx | hx)
  · exact ⟨T 1 ∪ V x, union_subset hT1 (hVb x hx), Or.inl ⟨b, rfl⟩, Or.inr ⟨t, rfl⟩, hTV x⟩
  · obtain rfl : t = 0 := hx
    refine ⟨T 1 ∪ V b ∪ T 0, union_subset (union_subset hT1 (hVb b hb)) ?_,
      Or.inl (Or.inl ⟨b, rfl⟩), Or.inr ⟨x, rfl⟩,
      (hTV b).union (b, 0) (Or.inr ⟨0, rfl⟩) ⟨b, rfl⟩ (hT 0)⟩
    rintro _ ⟨y, rfl⟩
    exact Or.inr (Or.inl rfl)
  · obtain rfl : t = 1 := hx
    exact ⟨T 1, hT1, ⟨b, rfl⟩, ⟨x, rfl⟩, hT 1⟩

/-- **The boundary of the thickened one-holed torus carries a loop of infinite order**, around the
first factor of the torus. -/
theorem exists_loop_torusBlock (x : boundary 3 TorusBlock) :
    ∃ y ∈ connectedComponent x, ∃ γ : FundamentalGroup (boundary 3 TorusBlock) y,
      ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ) := by
  have := connectedSpace_holedTorus
  obtain ⟨κ, hκ, hinj, hopen, -⟩ := exists_collar_side
  have h := HoledTorus.isTopologicalManifold_surface.boundary_prod_unitInterval
  change boundary 3 TorusBlock = _ at h
  have hconn := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_boundary_thickened
    HoledTorus.isTopologicalManifold_surface ⟨_, mem_boundary_collar hκ hinj hopen 1⟩)
  change PreconnectedSpace (boundary 3 TorusBlock) at hconn
  let ℓ : C(Circle, boundary 3 TorusBlock) := ⟨fun z => ⟨(⟨(z, 1), Or.inr (by simp)⟩, 1),
    h.superset (Or.inr (Or.inr rfl))⟩, by fun_prop⟩
  refine ⟨ℓ (Circle.exp 0), ?_, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((Circle.loop 0 1).map ℓ.continuous)), ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  · exact not_isOfFinOrder_of_circle ⟨fun p : TorusBlock => p.1.1.1, by fun_prop⟩
      ⟨fun z => (ℓ z).1, by fun_prop⟩ fun z => rfl

end FurtherTheory
