/-
The multiplicities of a union of two triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindingMap
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Windings of unions

A disc of unions of two discs, the first of which avoids a point, winds about its divisor as the
second does: contracting the first to its value at the centre changes no winding, and adding
constant points changes none.  So at a point outside the image of the first piece a triangle of
unions has the multiplicity of its second part.

## Main results

* `FloerTheory.BorderedUniqueness.hasWindingAt_appendTuple`: the winding.
* `FloerTheory.BorderedUniqueness.isTriangleMultiplicity_of_gluePair`: the multiplicity.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b : ℕ}

/-- **The winding of a union** about a point that the first part avoids is that of the second. -/
theorem hasWindingAt_appendTuple {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (a + b))}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S a)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S b)}
    (hu : ∀ z, u z = Stab.appendTuple (v z, w z)) {p : S} (hv : ∀ z, p ∉ points (v z))
    (hw : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (w z)) {n : ℤ}
    (hn : HasWindingAt p w n) : HasWindingAt p u n := by
  classical
  set o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let F₀ : C(SymmetricProductSpace S b, SymmetricProductSpace S (a + b)) :=
    ⟨fun s => Stab.appendTuple (v o, s),
      Stab.continuous_appendTuple.comp (continuous_const.prodMk continuous_id)⟩
  have h₀ : HasWindingAt p (F₀.comp w) n :=
    Stab.hasWindingAt_comp (f := id) (R := points (v o))
      (fun s => (Stab.points_appendTuple (v o, s)).trans (by rw [Multiset.map_id])) (hv o)
      (fun _ => Iff.rfl) continuousAt_id (Eventually.of_forall fun _ => rfl) hw hn
  -- contract the first part
  set ρ : ℝ × ℂ → closedBall (0 : ℂ) 1 := fun q =>
    if h : (q.1 : ℂ) * q.2 ∈ closedBall (0 : ℂ) 1 then ⟨_, h⟩ else o with hρ
  have hmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      (q.1 : ℂ) * q.2 ∈ closedBall (0 : ℂ) 1 := fun q hq => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hq.1.1]
    exact (mul_le_mul hq.1.2 (mem_closedBall_zero_iff.1 hq.2) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hρc : ContinuousOn ρ (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun q : ↥(Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) =>
      (⟨(q.1.1 : ℂ) * q.1.2, hmem q q.2⟩ : closedBall (0 : ℂ) 1)) (by fun_prop) fun q => ?_
    simp only [domRestrict_apply, hρ, dif_pos (hmem q q.2)]
  set F : ℝ × ℂ → SymmetricProductSpace S (a + b) := fun q =>
    Stab.appendTuple (v (ρ q), diskExtension w q.2) with hF
  refine (HasDiscWinding.of_homotopy SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (F := F) ?_ (fun s _ z hz P hP k hk => ?_)
    (h₀.congr fun z hz => ?_)).congr fun z hz => ?_
  · exact Stab.continuous_appendTuple.comp_continuousOn
      ((v.continuous.comp_continuousOn hρc).prodMk
      ((MultiplicityUnique.continuousOn_diskExtension w).comp continuous_snd.continuousOn
        fun q hq => hq.2))
  · have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h := mem_points_mk.2 ⟨k, hk⟩
    rw [hP, hF, Stab.points_appendTuple, Multiset.mem_add, diskExtension, dif_pos hz'] at h
    exact h.elim (hv _) (hw ⟨z, hz'⟩ (mem_sphere_zero_iff_norm.1 hz))
  · simp only [hF, diskExtension, dif_pos hz, F₀, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr
    simp [hρ, o]
  · simp only [hF, diskExtension, dif_pos hz, hu]
    congr
    simp only [hρ, Complex.ofReal_one, one_mul, dif_pos hz]

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] {d m : ℕ} {e : OpenPartialHomeomorph S S'}
  {A B C : Fin (d + m) → Set S'} {α β γ : Fin m → Set S'}
  {x y v : SymmetricProductSpace S' (d + m)} {x' y' v' : SymmetricProductSpace S' m}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + m))}
  {u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' m)}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **The multiplicity of a glued triangle** at a point outside the image is that of the second
triangle. -/
theorem isTriangleMultiplicity_of_gluePair
    (hu : IsWhitneyTriangle (torus A) (torus B) (torus C) x y v u)
    (hu₂ : IsWhitneyTriangle (torus α) (torus β) (torus γ) x' y' v' u₂)
    (hsrc : ∀ z, ∀ r ∈ points (u₁ z), r ∈ e.source)
    (hval : ∀ z, gluePair e (u₁ z, u₂ z) = u z) {p : S'} (hp : p ∉ e.target)
    (hoff : ∀ k, p ∉ A k ∧ p ∉ B k ∧ p ∉ C k) (hoff' : ∀ k, p ∉ α k ∧ p ∉ β k ∧ p ∉ γ k) {n : ℤ}
    (hn : IsTriangleMultiplicity p
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus A) (torus B) (torus C) x y v) n) :
    IsTriangleMultiplicity p
      (Quot.mk _ ⟨u₂, hu₂⟩ : TriangleClass (torus α) (torus β) (torus γ) x' y' v') n := by
  obtain ⟨k, hk, -⟩ := existsUnique_isTriangleMultiplicity (fun j => (hoff' j).1)
    (fun j => (hoff' j).2.1) (fun j => (hoff' j).2.2)
    (Quot.mk _ ⟨u₂, hu₂⟩ : TriangleClass (torus α) (torus β) (torus γ) x' y' v')
  have hk' := (isTriangleMultiplicity_mk_iff (fun j => (hoff' j).1) (fun j => (hoff' j).2.1)
    (fun j => (hoff' j).2.2) hu₂).1 hk
  let v₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d) :=
    ⟨fun z => Stab.mapPoints d e (u₁ z),
      (Stab.mapPoints d e).continuousOn.comp_continuous u₁.continuous hsrc⟩
  have hw : HasWindingAt p u k := by
    refine hasWindingAt_appendTuple (v := v₁) (w := u₂) (fun z => (hval z).symm) (fun z hz => ?_)
      (fun z hz => ?_) hk'
    · exact hp ((Stab.mapPoints d e).map_source (hsrc z) _ hz)
    · exact (triangle_boundary_off (fun j => (hoff' j).1) (fun j => (hoff' j).2.1)
        (fun j => (hoff' j).2.2) hu₂).1 z hz
  rwa [((isTriangleMultiplicity_mk_iff (fun j => (hoff j).1) (fun j => (hoff j).2.1)
    (fun j => (hoff j).2.2) hu).1 hn).unique SymmetricProductSpace.isQuotientMap_mk.surjective hw]

end FloerTheory.BorderedUniqueness

end
