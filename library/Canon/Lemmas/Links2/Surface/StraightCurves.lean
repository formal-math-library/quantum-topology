/-
Homotopic curves, curves in pairwise minimal position, and straight curves on the torus.
-/
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Links2.Surface.CurvePosition
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Published2.CurveHomotopy

/-!
# Families of curves and straight curves on the torus

* `CurveHomotopy.IsHomotopic.symm`, `CurveHomotopy.IsHomotopic.trans`: homotopy is an equivalence
  relation on simple closed curves.
* `CurveHomotopy.not_isHomotopic_torus_slopes`: straight curves of different slopes on the torus are
  not homotopic.
* `CurvePosition.arePairwiseMinimal_torus_slopes`, `CurvePosition.arePairwiseMinimal_three_slopes`:
  straight curves of two different slopes, and three of them that cross in pairs without a common
  point, are pairwise in minimal position.
-/

open Set Surface Topology

namespace Published2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C D D' : Set X}

namespace CurveHomotopy

/-- Two parametrisations of one curve differ by a homeomorphism of the circle. -/
theorem exists_homeomorph {γ δ : Circle → X} (hγ : IsEmbedding γ) (hδ : IsEmbedding δ)
    (h : range γ = range δ) : ∃ e : Circle ≃ₜ Circle, ∀ z, γ (e z) = δ z := by
  let e := (hδ.toHomeomorph.trans (Homeomorph.setCongr h.symm)).trans hγ.toHomeomorph.symm
  exact ⟨e, fun z => congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply _)⟩

/-- Every parametrisation of the first of two homotopic curves is homotopic to one of the second. -/
theorem IsHomotopic.exists_homotopic (h : IsHomotopic C D) {γ : C(Circle, X)} (hγ : IsEmbedding γ)
    (hC : range γ = C) : ∃ δ : C(Circle, X), IsEmbedding δ ∧ range δ = D ∧ γ.Homotopic δ := by
  obtain ⟨γ', δ, hγ', hδ, rfl, rfl, hh⟩ := h
  obtain ⟨e, he⟩ := exists_homeomorph hγ' hγ hC.symm
  refine ⟨δ.comp e, hδ.comp e.isEmbedding, ?_, ?_⟩
  · exact e.surjective.range_comp δ
  · have : γ = γ'.comp e := ContinuousMap.ext fun z => (he z).symm
    rw [this]
    exact hh.comp (.refl _)

/-- Homotopy of curves is symmetric. -/
theorem IsHomotopic.symm (h : IsHomotopic C D) : IsHomotopic D C := by
  obtain ⟨γ, δ, hγ, hδ, hC, hD, h⟩ := h
  exact ⟨δ, γ, hδ, hγ, hD, hC, h.symm⟩

/-- Homotopy of curves is transitive. -/
theorem IsHomotopic.trans (h : IsHomotopic C D) (h' : IsHomotopic D D') : IsHomotopic C D' := by
  obtain ⟨γ, δ, hγ, hδ, hC, hD, hh⟩ := h
  obtain ⟨ε, hε, hD', hh'⟩ := h'.exists_homotopic hδ hD
  exact ⟨γ, ε, hγ, hε, hC, hD', hh.trans hh'⟩

/-- A homeomorphism carries homotopic curves to homotopic curves. -/
theorem IsHomotopic.image (h : IsHomotopic C D) (e : X ≃ₜ Y) : IsHomotopic (e '' C) (e '' D) := by
  obtain ⟨γ, δ, hγ, hδ, rfl, rfl, hh⟩ := h
  exact ⟨(e : C(X, Y)).comp γ, (e : C(X, Y)).comp δ, e.isEmbedding.comp hγ, e.isEmbedding.comp hδ,
    range_comp e γ, range_comp e δ, (ContinuousMap.Homotopic.refl _).comp hh⟩

/-- Straight curves of different slopes on the torus are not homotopic. -/
theorem not_isHomotopic_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    ¬ IsHomotopic (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) := by
  intro h
  obtain ⟨δ, hδ, hr, hh⟩ := h.exists_homotopic
    (γ := ⟨_, Torus.continuous_slopeMap p q⟩) (Torus.isEmbedding_slopeMap hpq) rfl
  obtain ⟨e, he⟩ :=
    exists_homeomorph (Torus.isEmbedding_slopeMap hrs) hδ hr.symm
  -- the degrees of the two coordinates are `p`, `q` and multiples of `r`, `s` by one number
  obtain rfl : δ = (⟨_, Torus.continuous_slopeMap r s⟩ : C(Circle, Circle × Circle)).comp e :=
    ContinuousMap.ext fun z => (he z).symm
  have h1 :=
    Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hh)
  have h2 :=
    Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hh)
  rw [← ContinuousMap.comp_assoc, Circle.degree_comp] at h1 h2
  change Circle.degree ⟨fun z => z ^ p, _⟩ = Circle.degree ⟨fun z => z ^ r, _⟩ * _ at h1
  change Circle.degree ⟨fun z => z ^ q, _⟩ = Circle.degree ⟨fun z => z ^ s, _⟩ * _ at h2
  rw [Circle.degree_zpow, Circle.degree_zpow] at h1 h2
  exact hd (by rw [h1, h2]; ring)

end CurveHomotopy

namespace CurvePosition

/-- Minimal position is symmetric. -/
theorem InMinimalPosition.symm (h : InMinimalPosition C D) : InMinimalPosition D C :=
  ⟨h.right, h.left, inter_comm _ _ ▸ h.finite_inter, by
    rw [inter_comm, h.encard_inter, geometricIntersection_comm]⟩

/-- Minimal position is invariant under homeomorphisms. -/
theorem InMinimalPosition.image (h : InMinimalPosition C D) (e : X ≃ₜ Y) :
    InMinimalPosition (e '' C) (e '' D) :=
  ⟨h.left.image e.isEmbedding, h.right.image e.isEmbedding, by
    rw [← image_inter e.injective]
    exact h.finite_inter.image e, by
    rw [← image_inter e.injective, e.injective.encard_image, h.encard_inter,
      geometricIntersection_image]⟩

/-- Disjoint simple closed curves are in minimal position. -/
theorem InMinimalPosition.of_disjoint (hC : IsSimpleClosedCurve C) (hD : IsSimpleClosedCurve D)
    (h : Disjoint C D) : InMinimalPosition C D :=
  ⟨hC, hD, by simp [h.inter_eq], by
    rw [h.inter_eq, encard_empty, geometricIntersection_eq_zero_of_disjoint_self h]⟩

/-- Straight curves of two different slopes on the torus meet in `|p s - q r|` points and are in
minimal position. -/
theorem inMinimalPosition_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    InMinimalPosition (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) := by
  have hn := Torus.ncard_range_slopeMap_inter hpq hrs hd
  have hfin : (range (fun z : Circle => (z ^ p, z ^ q)) ∩
      range (fun z : Circle => (z ^ r, z ^ s))).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hn]; exact Int.natAbs_ne_zero.2 hd)
  refine ⟨⟨_, Torus.isEmbedding_slopeMap hpq, rfl⟩, ⟨_, Torus.isEmbedding_slopeMap hrs, rfl⟩,
    hfin, ?_⟩
  rw [geometricIntersection_torus_slope hpq hrs, ← hn, hfin.cast_ncard_eq]

/-- A homeomorphism carries curves in pairwise minimal position to such curves. -/
theorem ArePairwiseMinimal.image {ι : Type*} {c : ι → Set X} (h : ArePairwiseMinimal c)
    (e : X ≃ₜ Y) : ArePairwiseMinimal fun i => e '' c i where
  isSimpleClosedCurve i := (h.isSimpleClosedCurve i).image e.isEmbedding
  crossAt i j hij := by
    rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    exact (h.crossAt i j hij x ⟨hx, e.injective.mem_set_image.1 hx'⟩).image e.isOpenEmbedding
  inter_eq_empty i j k hij hjk hik := by
    rw [← image_inter e.injective, ← image_inter e.injective, h.inter_eq_empty i j k hij hjk hik,
      image_empty]
  inMinimalPosition i j hij := (h.inMinimalPosition i j hij).image e

/-- Straight curves of two different slopes on the torus are pairwise in minimal position. -/
theorem arePairwiseMinimal_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    ArePairwiseMinimal ![range fun z : Circle => (z ^ p, z ^ q),
      range fun z : Circle => (z ^ r, z ^ s)] := by
  have h := inMinimalPosition_torus_slopes hpq hrs hd
  have hx : ∀ x ∈ _, CrossAt _ _ x := fun x => LocalCrossing.exists_crossOnce_torus_slopes hpq hrs hd
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i j k _ _ _ => by omega⟩, fun i j hij => ?_⟩
  · fin_cases i
    exacts [h.left, h.right]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hx, fun x hx' => (hx x (inter_comm _ _ ▸ hx')).symm, absurd rfl hij]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, h.symm, absurd rfl hij]

/-- Three curves are pairwise in minimal position if any two of them are and they have no common
point. -/
theorem ArePairwiseMinimal.of_pairs {a b d : Set X} (hab : ArePairwiseMinimal ![a, b])
    (hbd : ArePairwiseMinimal ![b, d]) (had : ArePairwiseMinimal ![a, d]) (h : a ∩ b ∩ d = ∅) :
    ArePairwiseMinimal ![a, b, d] where
  isSimpleClosedCurve i := by
    fin_cases i
    exacts [hab.isSimpleClosedCurve 0, hab.isSimpleClosedCurve 1, hbd.isSimpleClosedCurve 1]
  crossAt i j hij := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hab.crossAt 0 1 (by decide), had.crossAt 0 1 (by decide),
      hab.crossAt 1 0 (by decide), absurd rfl hij, hbd.crossAt 0 1 (by decide),
      had.crossAt 1 0 (by decide), hbd.crossAt 1 0 (by decide), absurd rfl hij]
  inter_eq_empty i j k hij hjk hik := by
    refine eq_empty_of_forall_notMem fun x hx => eq_empty_iff_forall_notMem.1 h x ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hij
      | exact absurd rfl hjk
      | exact absurd rfl hik
      | exact ⟨⟨by assumption, by assumption⟩, by assumption⟩
  inMinimalPosition i j hij := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hab.inMinimalPosition 0 1 (by decide),
      had.inMinimalPosition 0 1 (by decide), hab.inMinimalPosition 1 0 (by decide),
      absurd rfl hij, hbd.inMinimalPosition 0 1 (by decide),
      had.inMinimalPosition 1 0 (by decide), hbd.inMinimalPosition 1 0 (by decide),
      absurd rfl hij]

/-- The straight curves `y = 1`, `x = 1` and `y = -x` on the torus cross in pairs and have no common
point; they are pairwise in minimal position. -/
theorem arePairwiseMinimal_three_slopes :
    ArePairwiseMinimal ![range fun z : Circle => (z, (1 : Circle)),
      range fun z : Circle => ((1 : Circle), z), range fun z : Circle => (z, -z)] := by
  have hA : range (fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ))) = range fun z => (z, 1) := by simp
  have hB : range (fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ))) = range fun z => (1, z) := by simp
  have hD : range (fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ))) = range fun z => (z, z) := by simp
  have h10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
  have h01 : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
  have h11 : IsCoprime (1 : ℤ) 1 := isCoprime_one_left
  have hab := arePairwiseMinimal_torus_slopes h10 h01 (by norm_num)
  have had := arePairwiseMinimal_torus_slopes h10 h11 (by norm_num)
  have hbd := arePairwiseMinimal_torus_slopes h01 h11 (by norm_num)
  rw [hA, hB] at hab
  rw [hA, hD] at had
  rw [hB, hD] at hbd
  let e : Circle ≃ₜ Circle := Homeomorph.mulLeft (-1)
  refine .of_pairs hab ?_ ?_ ?_
  · convert hbd.image ((Homeomorph.refl Circle).prodCongr e) using 1
    ext1 i
    fin_cases i
    · show _ = _ '' range _
      rw [← range_comp]
      exact (e.surjective.range_comp fun z => ((1 : Circle), z)).symm
    · show _ = _ '' range _
      rw [← range_comp]
      exact congrArg range (funext fun z => Prod.ext rfl (neg_one_mul z).symm)
  · convert had.image (e.prodCongr (Homeomorph.refl Circle)) using 1
    ext1 i
    fin_cases i
    · show _ = _ '' range _
      rw [← range_comp]
      exact (e.surjective.range_comp fun z => (z, (1 : Circle))).symm
    · show _ = _ '' range _
      rw [← range_comp]
      exact (e.surjective.range_comp fun z : Circle => (z, -z)).symm.trans
        (congrArg range (funext fun z => Prod.ext rfl (by simp [e])))
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨⟨x, rfl⟩, ⟨y, h⟩⟩, ⟨z, h'⟩⟩
    simp only [Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    have := congrArg (fun z : Circle => (z : ℂ)) h'
    norm_num at this

end CurvePosition

end Published2
