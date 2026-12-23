/-
Every class of triangles has the value of a small one up to twice the square.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.ChernSplice
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair

/-!
# Reduction to small triangles

Let `P` have square `m` and let every triply periodic domain pair with it, symmetrised, in a
multiple of `2 m`.  Two classes of triangles with the middle vertex `θ` whose first and whose
third vertices are joined by discs have Chern values on `P` that differ by a multiple of `2 m`,
as one is a translate of a splice of the other.  So a property of two classes of the ends and a
value that survives adding `2 m` holds for every class of triangles as soon as it holds for small
ones, one between any two classes of the ends that are met.

## Main results

* `FloerTheory.NegativeDefinite.exists_pairing_eq_add`: equal up to translates.
* `FloerTheory.NegativeDefinite.exists_least_periodic`, `FloerTheory.NegativeDefinite.dvd_of_form`:
  the divisibility from a form of rank one.
* `FloerTheory.NegativeDefinite.realised_of_small`: the reduction.
* `FloerTheory.NegativeDefinite.exists_outer_turns_of_periodic`: multiples of a middle circle.
-/

open scoped Manifold
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ}

/-- A family of attaching circles is a family of curves. -/
private theorem attaching_isCurveFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] in
/-- Transverse families cross. -/
private theorem transverse_crosses {g g' : Fin d → Circle → S}
    (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- Some periodic domain has at the circle `c l` a coefficient dividing all the others, nonzero
when some coefficient there is. -/
theorem exists_least_periodic {l : Fin d} {P₀ : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP₀ : HasPeriodicBoundary a b c z P₀ ja jb jc) (h0 : jc l ≠ 0) :
    ∃ (P : S → ℤ) (pa pb pc : Fin d → ℤ), HasPeriodicBoundary a b c z P pa pb pc ∧ pc l ≠ 0 ∧
      ∀ R ra rb rc, HasPeriodicBoundary a b c z R ra rb rc → pc l ∣ rc l := by
  let H : AddSubgroup ℤ :=
    { carrier := {j | ∃ R ra rb rc, HasPeriodicBoundary a b c z R ra rb rc ∧ rc l = j}
      zero_mem' := ⟨_, _, _, _, hP₀.combination 0 0 hP₀, by simp⟩
      add_mem' := by
        rintro _ _ ⟨R, ra, rb, rc, hR, rfl⟩ ⟨R', ra', rb', rc', hR', rfl⟩
        exact ⟨_, _, _, _, hR.combination 1 1 hR', by simp⟩
      neg_mem' := by
        rintro _ ⟨R, ra, rb, rc, hR, rfl⟩
        exact ⟨_, _, _, _, hR.combination (-1) 0 hR, by simp⟩ }
  obtain ⟨u, hu⟩ := Int.subgroup_cyclic H
  obtain ⟨P, pa, pb, pc, hP, rfl⟩ : u ∈ H := hu ▸ AddSubgroup.subset_closure rfl
  have key : ∀ j ∈ H, pc l ∣ j := fun j hj => by
    rw [hu, AddSubgroup.mem_closure_singleton] at hj
    obtain ⟨k, rfl⟩ := hj
    exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  refine ⟨P, pa, pb, pc, hP, fun h => h0 ?_,
    fun R ra rb rc hR => key _ ⟨R, ra, rb, rc, hR, rfl⟩⟩
  simpa [h] using key (jc l) ⟨P₀, ja, jb, jc, hP₀, rfl⟩

/-- With a form read at `c l` alone, the symmetrised pairing with a domain of least coefficient
there is a multiple of twice its square. -/
theorem dvd_of_form {l : Fin d} {c₀ : ℤ}
    (hform : ∀ R R' ra rb rc ra' rb' rc' q, HasPeriodicBoundary a b c z R ra rb rc →
      HasPeriodicBoundary a b c z R' ra' rb' rc' → HasIntersectionPairing a b c z R R' q →
        q = c₀ * rc l * rc' l)
    {pa pb pc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P pa pb pc)
    (hleast : ∀ R ra rb rc, HasPeriodicBoundary a b c z R ra rb rc → pc l ∣ rc l) {m : ℤ}
    (hm : HasIntersectionPairing a b c z P P m) {R : S → ℤ}
    (hR : IsTriplyPeriodicDomain a b c z R) {q q' : ℤ}
    (hq : HasIntersectionPairing a b c z P R q) (hq' : HasIntersectionPairing a b c z R P q') :
    ∃ w, q + q' = 2 * m * w := by
  obtain ⟨ra, rb, rc, hR⟩ := hR
  obtain ⟨w, hw⟩ := hleast R ra rb rc hR
  refine ⟨w, ?_⟩
  rw [hform _ _ _ _ _ _ _ _ _ hP hR hq, hform _ _ _ _ _ _ _ _ _ hR hP hq',
    hform _ _ _ _ _ _ _ _ _ hP hP hm, hw]
  ring

/-- A periodic domain whose coefficient at `b l₀` is `p` makes `p` times that circle a combination
of the outer families, when the other middle circles are ones of the last family. -/
theorem exists_outer_turns_of_periodic (hT : IsPointedTriple a b c z) {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {l₀ : Fin d}
    (hspan : ∀ k, k ≠ l₀ → ∃ ν : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨b k, (attaching_isCurveFamily hT.2.2.1).continuous k⟩) =
        ∑ i, ν i * Circle.degree
          (u.comp ⟨c i, (attaching_isCurveFamily hT.2.2.2.1).continuous i⟩)) :
    ∃ μ ν : Fin d → ℤ, ∀ u : C(S, Circle),
      jb l₀ * Circle.degree (u.comp ⟨b l₀, (attaching_isCurveFamily hT.2.2.1).continuous l₀⟩) =
        ∑ k, μ k * Circle.degree
          (u.comp ⟨a k, (attaching_isCurveFamily hT.2.1).continuous k⟩) +
          ∑ k, ν k * Circle.degree
            (u.comp ⟨c k, (attaching_isCurveFamily hT.2.2.2.1).continuous k⟩) := by
  classical
  choose ν₁ hν₁ using hspan
  let νs : Fin d → Fin d → ℤ := fun k => if hk : k = l₀ then 0 else ν₁ k hk
  refine ⟨-ja, -jc - ∑ k, jb k • νs k, fun u => ?_⟩
  have h0 := LinearMap.congr_fun (AbsoluteGrading.sum_smul_degree_eq_zero hT hP)
    (Bruschlinsky.cls u)
  simp only [LinearMap.add_apply, AbsoluteGrading.circleSum_cls, LinearMap.zero_apply] at h0
  have h₁ : ∀ k, jb k * Circle.degree
        (u.comp ⟨b k, (attaching_isCurveFamily hT.2.2.1).continuous k⟩) =
      (if k = l₀ then jb k * Circle.degree
        (u.comp ⟨b k, (attaching_isCurveFamily hT.2.2.1).continuous k⟩) else 0) +
      ∑ i, jb k * νs k i * Circle.degree
        (u.comp ⟨c i, (attaching_isCurveFamily hT.2.2.2.1).continuous i⟩) := fun k => by
    by_cases hk : k = l₀
    · simp [νs, hk]
    · simp [νs, hk, mul_assoc, ← Finset.mul_sum, ← hν₁ k hk u]
  rw [Finset.sum_congr rfl fun k _ => h₁ k, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ l₀, if_pos (Finset.mem_univ l₀), Finset.sum_comm] at h0
  simp only [Pi.neg_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
  linarith

variable [Nonempty S] {θ x x₀ v v₀ : SymmetricProductSpace S d}

/-- **Classes with joined vertices have values equal up to translates by the domain.** -/
theorem exists_pairing_eq_add (hd : 2 ≤ d) (hT : IsPointedTriple a b c z)
    (hP : IsTriplyPeriodicDomain a b c z P) {m : ℤ}
    (hdiv : ∀ R, IsTriplyPeriodicDomain a b c z R → ∀ q q',
      HasIntersectionPairing a b c z P R q → HasIntersectionPairing a b c z R P q' →
        ∃ w, q + q' = 2 * m * w)
    (φ₁ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x₀)
    (φ₃ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v₀ v)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x₀ θ v₀}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    {l₀ l : ℤ} (hl₀ : HasTriangleChernPairing z ψ₀ P l₀) (hl : HasTriangleChernPairing z ψ P l) :
    ∃ w, l = l₀ + 2 * m * w := by
  have ha := attaching_isCurveFamily hT.2.1
  have hb := attaching_isCurveFamily hT.2.2.1
  have hc := attaching_isCurveFamily hT.2.2.2.1
  have hab := transverse_crosses hT.2.2.2.2.1
  have hac := transverse_crosses hT.2.2.2.2.2.1
  have hbc := transverse_crosses hT.2.2.2.2.2.2.1
  have hz : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]
  have hl₁ := hasTriangleChernPairing_spliceThird ha hb hc hab hbc hac hz φ₃
    (hasTriangleChernPairing_spliceFirst ha hb hc hab hbc hac hz φ₁ hl₀)
  obtain ⟨R, hR, ht⟩ := exists_isTranslatedBy_of_vertices ha hb hc z
    (spliceThird (spliceFirst φ₁ ψ₀) φ₃) ψ
  obtain ⟨q, hq⟩ := hP.exists_intersectionPairing hR
  obtain ⟨q', hq'⟩ := hR.exists_intersectionPairing hP
  obtain ⟨w, hw⟩ := hdiv R hR q q' hq hq'
  refine ⟨w, ?_⟩
  rw [(hT.hasQuadraticIndex hd).pairing_translate
    (AbsoluteGrading.hasFreeSides_of_isPointedTriple hT) ht hR hP hq hq' hl₁ hl]
  linarith

/-- **Reduction to small triangles.**  A property of classes `t`, `t'` of the ends and a value
that survives adding multiples of twice the square holds at the value of every class of triangles
between generators of `t` and `t'`, when it holds at the values of small ones and one of them
lies between any two classes that are met. -/
theorem realised_of_small {A B : Type*} (hd : 2 ≤ d) (hT : IsPointedTriple a b c z)
    (hP : IsTriplyPeriodicDomain a b c z P) {m : ℤ}
    (hdiv : ∀ R, IsTriplyPeriodicDomain a b c z R → ∀ q q',
      HasIntersectionPairing a b c z P R q → HasIntersectionPairing a b c z R P q' →
        ∃ w, q + q' = 2 * m * w)
    (G : A → Set (SymmetricProductSpace S d)) (G' : B → Set (SymmetricProductSpace S d))
    (hjoin : ∀ t, ∀ x ∈ G t, ∀ y ∈ G t,
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y))
    (hjoin' : ∀ t', ∀ x ∈ G' t', ∀ y ∈ G' t',
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x y))
    {Small : ∀ x v, TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x θ v → Prop}
    {Realised : A → B → ℤ → Prop}
    (hshift : ∀ t t' l w, Realised t t' l → Realised t t' (l + 2 * m * w))
    (hsmall : ∀ t t' x v ψ l, x ∈ G t → v ∈ G' t' → Small x v ψ →
      HasTriangleChernPairing z ψ P l → Realised t t' l)
    (hmeet : ∀ t t' x v, x ∈ G t → v ∈ G' t' →
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v →
        ∃ x₀ ∈ G t, ∃ v₀ ∈ G' t', ∃ ψ₀, Small x₀ v₀ ψ₀)
    {t : A} {t' : B}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v} {l : ℤ}
    (hx : x ∈ G t) (hv : v ∈ G' t') (hl : HasTriangleChernPairing z ψ P l) :
    Realised t t' l := by
  obtain ⟨x₀, hx₀, v₀, hv₀, ψ₀, hψ₀⟩ := hmeet t t' x v hx hv ψ
  obtain ⟨L, -, -, hL⟩ := (hT.hasQuadraticIndex hd).exists_pairing ψ₀
  have hl₀ := (hL P hP (L P)).2 rfl
  obtain ⟨w, rfl⟩ := exists_pairing_eq_add hd hT hP hdiv (hjoin t x hx x₀ hx₀).some
    (hjoin' t' v₀ hv₀ v hv).some hl₀ hl
  exact hshift _ _ _ w (hsmall _ _ _ _ _ _ hx₀ hv₀ hψ₀ hl₀)

end FloerTheory.NegativeDefinite

end
