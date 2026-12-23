/-
Triply periodic domains in the placed ends of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Identification
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.SideDomain

/-!
# Triply periodic domains in the placed ends

The four-manifold of a Heegaard triple contains its two ends `M` and `N` and the product of the
first handlebody and the interval between them.  Every triply periodic domain has a two-cycle there.

## Main result

* `FloerAnalysis.TripleManifold.IsGluing.exists_isClosedDomain`: the two-cycle.
-/

open Set Topology Function AlgebraicTopology

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {V : Fin 3 → Type}
  [∀ i, TopologicalSpace (V i)] {k : ∀ i, S × ℝ → V i} {X M N : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X} {d : ℕ}
  {ι : Fin 3 → S → Manifold3.handlebody d} {h : Space ι ≃ₜ X} {a b g : Fin d → Circle → S} {z : S}
  {u : V 0 → M} {v : V 1 → M} {u' : V 0 → N} {v' : V 2 → N} {c : M × unitInterval → X} {e : N → X}

/-- **The two-cycle of a triply periodic domain in the placed ends.** -/
theorem IsGluing.exists_isClosedDomain (hG : IsGluing k j f) (hT : IsPointedTriple a b g z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, g] i) (ι i))
    (hf : ∀ (t : triangle) p, h (Quot.mk _ (.inl (t, p))) = f (t, p))
    (hs : ∀ (i : Fin 3) (t : side i), range (fun u => h (Quot.mk _ (.inr ⟨i, t, u⟩))) =
      (fun v => j i (projIcc 0 1 zero_le_one (ray i t), v)) '' (k i '' (univ ×ˢ Ioi 0))ᶜ)
    (hcu : ∀ y t, c (u y, t) = j 0 (t, y)) (hcv : ∀ y, c (v y, 0) = j 1 (1, y))
    (hev : ∀ y, e (v' y) = j 2 (0, y)) {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b g z P ja jb jc) :
    ∃ ζ, IsCobordismMap.IsClosedDomain (c '' (range (fun p => u (k 0 (p, 0))) ×ˢ univ))
      (c '' ((u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) ×ˢ univ))
      ((fun q => c (q, 0)) '' (v '' (k 1 '' (univ ×ˢ Ioi 0))ᶜ))
      (e '' (v' '' (k 2 '' (univ ×ˢ Ioi 0))ᶜ)) (fun i => (fun p => c (u (k 0 (p, 0)), 0)) ∘ a i)
      (fun i => (fun p => c (u (k 0 (p, 0)), 0)) ∘ b i)
      (fun i => (fun p => c (u (k 0 (p, 0)), 1)) ∘ g i) ja jb jc ζ ∧
        IsDomainCycle h a b g ja jb jc ζ := by
  obtain ⟨ζ, hζ, hζ'⟩ := exists_isClosedDomain_side (h := h) hT hι hP
  have hside (r : unitInterval) (p : S) : c (u (k 0 (p, 0)), r) = f (⟨1 - r, r⟩, p) := by
    refine (hcu _ _).trans ((hG.apply_end 0 (r, p, 0)).trans (congrArg (fun t => f (t, p)) ?_))
    show polar 0 r (Real.tanh 0) = _
    simp [polar]
  have h2 : ⇑(level h ⟨vertex 2, vertex_mem 2⟩) = fun p => c (u (k 0 (p, 0)), 0) := funext fun p =>
    (hf _ p).trans ((congrArg (fun t => f (t, p)) (by simp [vertex, Complex.ext_iff])).trans
      (hside 0 p).symm)
  have h1 : ⇑(level h ⟨vertex 1, vertex_mem 1⟩) = fun p => c (u (k 0 (p, 0)), 1) := funext fun p =>
    (hf _ p).trans ((congrArg (fun t => f (t, p)) (by simp [vertex, Complex.ext_iff])).trans
      (hside 1 p).symm)
  rw [h1, h2] at hζ
  refine ⟨ζ, hζ.mono ?_ (iUnion_subset fun t => ?_) ?_ ?_, hζ'⟩
  · rintro _ ⟨⟨⟨t, ht, ht'⟩, p⟩, rfl⟩
    have h3 : 1 - t.re - t.im = 0 := ht'
    have h4 : t.im ∈ unitInterval := ⟨ht 1, by linarith [show 0 ≤ t.re from ht 2]⟩
    refine ⟨(u (k 0 (p, 0)), ⟨t.im, h4⟩), ⟨⟨p, rfl⟩, trivial⟩, ?_⟩
    refine (hside _ p).trans ((congrArg (fun t => f (t, p)) ?_).trans (hf _ p).symm)
    exact Complex.ext (by linarith) rfl
  · refine (hs 0 t).trans_subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(u y, _), ⟨⟨y, hy, rfl⟩, trivial⟩, hcu _ _⟩
  · refine (hs 1 _).trans_subset ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨v y, ⟨y, hy, rfl⟩, (hcv y).trans (congrArg (fun r => j 1 (r, y)) ?_)⟩
    have h3 : ray 1 (vertex 2) = 1 := by simp [ray, coord_vertex]
    exact ((congrArg (projIcc 0 1 zero_le_one) h3).trans (projIcc_right _)).symm
  · refine (hs 2 _).trans_subset ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨v' y, ⟨y, hy, rfl⟩, (hev y).trans (congrArg (fun r => j 2 (r, y)) ?_)⟩
    have h3 : ray 2 (vertex 1) = 0 := by simp [ray, coord_vertex]
    exact ((congrArg (projIcc 0 1 zero_le_one) h3).trans (projIcc_left _)).symm

end FloerAnalysis.TripleManifold
