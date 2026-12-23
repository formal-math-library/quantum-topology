/-
The holonomies round the loops of the slices of a product as a field on the four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathCover

/-!
# Holonomies on the slices

On the product of an interval of times with a closed three-manifold the holonomies round the loops
of a layer in the slices are given by families of paths.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isHolonomyField`: the field of these holonomies.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A quaternion which commutes with all others is real. -/
theorem eq_coe_re_of_commute {x : ℍ[ℝ]} (h : ∀ y : ℍ[ℝ], Commute x y) : x = (x.re : ℍ[ℝ]) := by
  obtain ⟨u, hu⟩ : ∃ u : ℍ[ℝ], u.re = 0 ∧ u.imI = 1 ∧ u.imJ = 0 ∧ u.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℍ[ℝ], v.re = 0 ∧ v.imI = 0 ∧ v.imJ = 1 ∧ v.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h1 : (x * u).imJ = (u * x).imJ := by rw [(h u).eq]
  have h2 : (x * u).imK = (u * x).imK := by rw [(h u).eq]
  have h3 : (x * v).imK = (v * x).imK := by rw [(h v).eq]
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, hu, hv] at h1 h2 h3
  ext <;> simp <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {S : Set ℝ} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {c : F → N} {D : Set F} {b : Fin 3 → F} {k : Fin 3} {r : ℝ}
  {hf : IsLocalFrameOn J E' ∞ f univ}

/-- **The holonomies round the loops of the slices** are given by families of paths. -/
theorem IsProductPart.isHolonomyField (h : IsProductPart G f e S τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hc : IsLoopCoordinates q f c D b k r) (L : LoopLayer hf q) (hL0 : L.speed ≠ 0)
    (hLr : L.region = IsLoopCoordinates.region G c D) (hLd : L.direction = k)
    (hLf : ∀ (g : G), ∀ x ∈ D, ∀ s, L.flow s (g • c x) = g • c (x + (L.speed * s) • b k)) :
    IsHolonomyField e q {x | τ x ∈ S ∧ (j.symm x).2 ∈ L.region} τ
      (fun A x => L.holonomy (fun i y => productForm R j A i.succ (τ x, y)) (j.symm x).2)
      fun A a x => L.holonomyDeriv (fun i y => productForm R j A i.succ (τ x, y))
        (fun i y => productForm R j a i.succ (τ x, y)) (j.symm x).2 := by
  have hj : ∀ t ∈ S, ∀ y, j.symm (j (t, y)) = (t, y) := fun t hs y =>
    j.left_inv (h.mem_source (p := (t, y)) hs)
  have hx : ∀ {x}, τ x ∈ S → j (τ x, (j.symm x).2) = x := fun {x} hx => by
    rw [← h.symm_fst hx]
    exact j.right_inv (h.target_eq.superset hx)
  have hτ : ∀ (g : G) {x}, τ x ∈ S → τ (g • x) = τ x ∧ (j.symm (g • x)).2 = g • (j.symm x).2 :=
    fun g {x} hs => by
      have h1 : g • x = j (τ x, g • (j.symm x).2) := by
        rw [h.smul g _ _ hs, hx hs]
      refine ⟨?_, by rw [h1, hj _ hs]⟩
      rw [h1]
      exact h.height (τ x, g • (j.symm x).2) hs
  have hA : ∀ {A : Fin 4 → M → ℍ[ℝ]} {t}, IsConnection I q A → t ∈ S →
      IsConnection J q fun (i : Fin 3) y => productForm R j A i.succ (t, y) := fun hA hs =>
    (h.isConnectionPath he ht ht' hA (φ := fun _ => _) contDiff_const fun _ => hs).isConnection 0
  refine ⟨fun {A} g {x} hA' hU => ?_, fun {A a} g {x} hA' ha' hU => ?_,
    fun g {x} hU => ⟨(hτ g hU.1).1.symm ▸ hU.1, (hτ g hU.1).2.symm ▸ ?_⟩,
    fun g {x} hU => (hτ g hU.1).1, fun {x} hU => ?_⟩
  · simp only [hτ g hU.1]
    exact LoopLayer.holonomy_smul_point ht'.ne_zero (hA hA' hU.1) hU.2 g
  · simp only [hτ g hU.1]
    exact LoopLayer.holonomyDeriv_smul_point ht'.ne_zero (hA hA' hU.1) (hA ha' hU.1) hU.2 g
  · exact L.smul_mem g hU.2
  · obtain ⟨hs, hy⟩ := hU
    obtain ⟨g₁, hg₁, hq⟩ := L.exists_flow_one hy
    rw [hLr] at hy
    obtain ⟨g₀, x₀, hx₀, hgx⟩ := hy
    rw [← hgx, hLf g₀ x₀ hx₀, mul_one] at hg₁
    obtain ⟨γ, hγ, hxγ, hγp⟩ :=
      h.exists_pathFamily hf ht' (hc.translate ht' g₀) hL0 hx₀ hg₁ hs (e := e)
    have key : ∀ p ∈ γ.box, ∃ t ∈ S, ∃ z ∈ L.region, γ.coord p = j (t, z) ∧
        (∀ s, γ.point (s, p) = j (t, L.flow s z)) ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) s, γ.along A (s, p) =
          L.along (fun i y => productForm R j A i.succ (t, y)) z s := fun p hp => by
      obtain ⟨t, hts, z, hz, hpz⟩ := hγp p hp
      have h1 : ∀ s, γ.point (s, p) = j (t, L.flow s (g₀ • c z)) := fun s => by
        rw [hLf g₀ z hz]
        exact (hpz s).1
      have hzr : g₀ • c z ∈ L.region := hLr ▸ ⟨g₀, z, hz, rfl⟩
      refine ⟨t, hts, g₀ • c z, hzr, ?_, h1, fun A s => ?_⟩
      · have h2 := h1 0
        rwa [L.flow_zero hzr, PathFamily.point, γ.path_zero, add_zero] at h2
      · simp only [PathFamily.along, h1, (hpz s).2, LoopLayer.along, productForm, hLf g₀ z hz, hLd,
          Finset.smul_sum, smul_smul]
    set ε := (q g₁).re with hε
    have hqε : q γ.element = (ε : ℍ[ℝ]) := by
      rw [hγ]
      exact eq_coe_re_of_commute hq
    have h1 : ε * ε = 1 := by
      have h2 := ht'.norm_eq_one γ.element
      rw [hqε, Quaternion.norm_coe, Real.norm_eq_abs] at h2
      rw [← abs_mul_abs_self, h2, one_mul]
    refine ⟨γ, ε, h1, ?_, ?_, fun p hp s => ?_, fun A _ p hp => ?_, fun A a _ _ p hp => ?_⟩
    · rwa [hgx, hx hs] at hxγ
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨t, hts, z, hz, hpz, -⟩ := key p hp
      rw [hpz]
      exact ⟨(h.height (t, z) hts).symm ▸ hts, (hj t hts z).symm ▸ hz⟩
    · obtain ⟨t, hts, z, hz, hpz, hps, -⟩ := key p hp
      rw [hpz, hps]
      exact Eq.trans (b := t) (h.height (t, L.flow s z) hts) (h.height (t, z) hts).symm
    · obtain ⟨t, hts, z, hz, hpz, -, hpA⟩ := key p hp
      have h3 : τ (j (t, z)) = t := h.height (t, z) hts
      simp only [PathFamily.holonomy, hqε, hpA, hpz, h3, hj t hts, Quaternion.star_coe,
        Quaternion.coe_mul_eq_smul]
      rfl
    · obtain ⟨t, hts, z, hz, hpz, -, hpA⟩ := key p hp
      have h3 : τ (j (t, z)) = t := h.height (t, z) hts
      simp only [PathFamily.holonomyDeriv, hqε, hpA, hpz, h3, hj t hts, Quaternion.star_coe,
        Quaternion.coe_mul_eq_smul]
      rfl

end FurtherProofs.PropertyP
