/-
Lemmas only: coherent systems twisted by the multiplicities at two points.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Twist

/-!
# Systems twisted by two points

For two points `p`, `q` off two families of curves on a connected surface the parity of the
difference of the multiplicities of a class at `p` and at `q` multiplies under gluing and is not
changed by sums with spheres, whose domains are constant.  So it twists coherent systems of
orientations (Ozsváth and Szabó, Definition 3.11), multiplying the signs of the disks of a class
by it.

## Main results

* `FloerTheory.PointTwist.twist`: the twisted system.
* `FloerTheory.PointTwist.diskSign_twist`: the signs of its disks.

This file contains lemmas and their definitions only.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FloerTheory.PointTwist

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S}

/-- The parity of the difference of the multiplicities of a class at two points. -/
def parity (p q : S) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) : ℤˣ :=
  (-1) ^ ((exists_isDomain φ).choose p - (exists_isDomain φ).choose q)

/-- The parity is read from every domain of the class. -/
theorem parity_eq {p q : S} (hp : p ∈ offCurves a b) (hq : q ∈ offCurves a b)
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y} {f : S → ℤ}
    (hf : IsDomain a b φ f) : parity p q φ = (-1) ^ (f p - f q) := by
  rw [parity, (exists_isDomain φ).choose_spec.eqOn hf hp, (exists_isDomain φ).choose_spec.eqOn hf hq]

section Twist

variable [PreconnectedSpace S] {c e : Fin d → Circle → S}
  [T2Space (SymmetricProductSpace S d)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  (hc : IsCurveFamily c) (he : IsCurveFamily e) (hce : Crosses c e) {p q : S}
  (hp : p ∈ offCurves (range ∘ c) (range ∘ e)) (hq : q ∈ offCurves (range ∘ c) (range ∘ e))

/-- The system `o` twisted by the parity at `p` and `q`. -/
def twist (o : CoherentOrientation 𝒥 (torus (range ∘ c)) (torus (range ∘ e))) :
    CoherentOrientation 𝒥 (torus (range ∘ c)) (torus (range ∘ e)) :=
  Orientation.twist o (fun x y (φ : WhitneyClass (torus (range ∘ c)) (torus (range ∘ e))
      (x : SymmetricProductSpace S d) y) => parity p q φ)
    (fun x y z φ φ' ψ r r' R T hr hr' hst hst' _ hT hψ => by
      obtain ⟨f, hf⟩ := exists_isDomain φ
      obtain ⟨g, hg⟩ := exists_isDomain φ'
      rw [parity_eq hp hq hf, parity_eq hp hq hg,
        parity_eq hp hq (Orientation.isDomain_add_of_isOver_glue x.2 y.2 z.2 hr hr' hst hst' hT hψ
          hf hg), ← zpow_add]
      congr 1
      simp only [Pi.add_apply]
      ring)
    (fun x y φ φ' J r r' n M pt v hr hr' hs => by
      obtain ⟨f, hf⟩ := exists_isDomain φ
      obtain ⟨g, hg⟩ := exists_isDomain φ'
      obtain ⟨k, hk⟩ := Orientation.exists_eq_add_const_of_isSphereSum hc he hce hr hr' hs hf hg
      rw [parity_eq hp hq hf, parity_eq hp hq hg, hk p hp, hk q hq]
      congr 1
      ring)

variable {o : CoherentOrientation 𝒥 (torus (range ∘ c)) (torus (range ∘ e))}
  {x y : ↥(torus (range ∘ c) ∩ torus (range ∘ e))}
  {φ : WhitneyClass (torus (range ∘ c)) (torus (range ∘ e)) (x : SymmetricProductSpace S d) y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The twisted system gives a disk the sign times the parity of its class. -/
theorem hasDiskSign_twist {ε : ℤ} (h : o.HasDiskSign J φ O ε) :
    (twist hc he hce hp hq o).HasDiskSign J φ O (parity p q φ * ε) := by
  obtain ⟨hJ, hO, u, huO, r, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨hJ, hO, u, huO, r, b, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  show (parity p q φ : ℤ) * o.sign φ J r b = parity p q φ * ε
  rw [h8]

/-- The signed weight of a disk with a sign changes by the parity of its class. -/
theorem diskSign_twist (h : o.diskSign J φ O ≠ 0) :
    (twist hc he hce hp hq o).diskSign J φ O = parity p q φ * o.diskSign J φ O := by
  classical
  have key : ∀ (o' : CoherentOrientation 𝒥 (torus (range ∘ c)) (torus (range ∘ e))) (δ : ℤ),
      o'.HasDiskSign J φ O δ → (δ = 1 ∨ δ = -1) → o'.diskSign J φ O = δ := fun o' δ hδ hδ' => by
    rcases hδ' with rfl | rfl
    · exact if_pos hδ
    · rw [CoherentOrientation.diskSign,
        if_neg (fun h1 => absurd (Orientation.hasDiskSign_unique o' h1 hδ) (by norm_num)),
        if_pos hδ]
  unfold CoherentOrientation.diskSign at h
  split_ifs at h with h1 h2
  · rw [key o 1 h1 (Or.inl rfl), key _ _ (hasDiskSign_twist hc he hce hp hq h1)]
    rcases Int.units_eq_one_or (parity p q φ) with e' | e' <;> simp [e']
  · rw [key o (-1) h2 (Or.inr rfl), key _ _ (hasDiskSign_twist hc he hce hp hq h2)]
    rcases Int.units_eq_one_or (parity p q φ) with e' | e' <;> simp [e']
  · exact absurd rfl h

end Twist

end FloerTheory.PointTwist
