import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.FlippedCollar
import Canon.Lemmas.StatementNotions.OneBall.Affine

/-!
# Cylinders that are bent into their lower half

The cylinder on a manifold is homeomorphic to its lower half by a map that preserves the bottom and
the lower half of the side: the upper half of the side is bent into the top.

## Main results

* `PLBlob.Manifold.exists_homeo_cylinder_two`
-/

open Set PLBlob PLTopology Function

noncomputable section

namespace PLTopology

/-- The piecewise-linear homeomorphism of the plane that is the identity on the points above the
diagonal of the right upper quadrant and shrinks the rest of this quadrant. -/
def bend (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - q.2 - max 0 (q.1 - q.2) / 2 + (q.2 + max 0 (q.2 - max 0 (q.1 - q.2))) / 2,
    (q.2 + max 0 (q.2 - max 0 (q.1 - q.2))) / 2)

/-- The inverse of `PLTopology.bend`. -/
def straighten (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - q.2 + max 0 (q.1 - q.2) + (q.2 + q.2 - max 0 (q.2 - max 0 (q.1 - q.2))),
    q.2 + q.2 - max 0 (q.2 - max 0 (q.1 - q.2)))

theorem bend_of_le {s h : ℝ} (hs : s ≤ h) (hh : 0 ≤ h) : bend (s, h) = (s, h) := by
  simp only [bend, max_eq_left (sub_nonpos.2 hs), sub_zero, max_eq_right hh]
  ext <;> ring

theorem leftInverse_straighten_bend : LeftInverse straighten bend := fun q ↦ by
  simp only [straighten, bend, max_def]
  ext <;> split_ifs <;> linarith

theorem leftInverse_bend_straighten : LeftInverse bend straighten := fun q ↦ by
  simp only [straighten, bend, max_def]
  ext <;> split_ifs <;> linarith

theorem isPLOn_bend : IsPLOn bend univ ∧ IsPLOn straighten univ := by
  have h1 : IsPLOn (Prod.fst : ℝ × ℝ → ℝ) univ := isPLOn_affine (LinearMap.fst ℝ ℝ ℝ).toAffineMap _
  have h2 : IsPLOn (Prod.snd : ℝ × ℝ → ℝ) univ := isPLOn_affine (LinearMap.snd ℝ ℝ ℝ).toAffineMap _
  have h3 := (isPLOn_const 0 univ).max (h1.sub h2)
  have h4 := (isPLOn_const 0 univ).max (h2.sub h3)
  have half : IsPLOn (fun x : ℝ ↦ x / 2) univ :=
    isPLOn_of_isLinearMap ⟨fun x y ↦ add_div x y 2, fun c x ↦ mul_div_assoc c x 2⟩ univ
  have h5 := half.comp (h2.add h4) (mapsTo_univ _ _)
  have h6 := (h2.add h2).sub h4
  exact ⟨(((h1.sub h2).sub (half.comp h3 (mapsTo_univ _ _))).add h5).prodMk h5,
    (((h1.sub h2).add h3).add h6).prodMk h6⟩

theorem bend_mem_iff {m a : Prop} (q : ℝ × ℝ) :
    ((bend q).1 ∈ Icc 0 1 ∧ ((bend q).2 = 0 ∧ m ∨ (bend q).2 ∈ Icc 0 1 ∧ a)) ↔
      q.1 ∈ Icc 0 2 ∧ (q.2 = 0 ∧ m ∨ q.2 ∈ Icc 0 1 ∧ a) := by
  have h1 : ((bend q).1 ∈ Icc 0 1 ∧ (bend q).2 = 0) ↔ q.1 ∈ Icc 0 2 ∧ q.2 = 0 := by
    simp only [bend, max_def, mem_Icc]
    split_ifs <;> constructor <;> rintro ⟨⟨_, _⟩, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  have h2 : ((bend q).1 ∈ Icc 0 1 ∧ (bend q).2 ∈ Icc 0 1) ↔ q.1 ∈ Icc 0 2 ∧ q.2 ∈ Icc 0 1 := by
    simp only [bend, max_def, mem_Icc]
    split_ifs <;> constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  simp only [and_or_left, ← and_assoc, h1, h2]

end PLTopology

namespace PLBlob.Manifold

variable {k : ℕ}

/-- The homeomorphism of cylinders given by a homeomorphism of manifolds. -/
def cylinderMap {X Y : Manifold k} (κ : X.Homeo Y) (J : OneBall) :
    (X.cylinder J).Homeo (Y.cylinder J) :=
  have h {X Y : Manifold k} (κ : X.Homeo Y) : IsPL fun q : X.cylinder J ↦
      Y.slice (X.cylinderHeight J q) (κ (X.cylinderProj J q)) :=
    isPL_cons (X.isPL_cylinderHeight J) (κ.isPL.comp (X.isPL_cylinderProj J)) fun _ ↦ rfl
  { toFun q := Y.slice (X.cylinderHeight J q) (κ (X.cylinderProj J q))
    invFun q := X.slice (Y.cylinderHeight J q) (κ.symm (Y.cylinderProj J q))
    left_inv _ := cylinder_ext rfl (κ.symm_apply_apply _)
    right_inv _ := cylinder_ext rfl (κ.apply_symm_apply _)
    continuous_toFun := (h κ).continuous
    continuous_invFun := (h κ.symm).continuous
    isPL_toFun := h κ
    isPL_invFun := h κ.symm }

/-- **A cylinder is bent into its lower half.**  The map preserves the bottom and the lower half of
the side. -/
theorem exists_homeo_cylinder_two (R : Manifold k) :
    ∃ e : (R.cylinder (.mk two_pos)).Homeo (R.cylinder .unit),
      (∀ y, e (R.cylinderStart _ y) = R.cylinderStart _ y) ∧
        ∀ q, R.cylinderProj .unit q ∈ R.rim →
          e (R.cylinderIncl (OneBall.subset_left zero_lt_one one_lt_two) q) = q := by
  cases k with
  | zero =>
    obtain ⟨f⟩ := OneBall.nonempty_hom (.mk two_pos) .unit
    exact ⟨R.cylinderHomeo f, fun y ↦ cylinder_ext (FurtherNotions.Interval.map_first f) rfl,
      fun q hq ↦ hq.elim⟩
  | succ k =>
    obtain ⟨e, he⟩ := exists_homeo_withCollar R .unit
    let θ : ((withCollar R .unit).cylinder (.mk two_pos)).Homeo
        ((withCollar R .unit).cylinder .unit) :=
      (planeHomeo R.ambientDim isPLOn_bend.1 isPLOn_bend.2 leftInverse_straighten_bend
        leftInverse_bend_straighten).restrict (subset_univ _) (subset_univ _)
          fun q ↦ (bend_mem_iff (q.1 0, q.1 1)).symm
    have key (q : R.cylinder .unit) (hq : (R.cylinderHeight .unit q).1 ≤
        ((BoundaryPart.whole R).collarHeight (e.symm (R.cylinderProj .unit q))).1) :
        ((cylinderMap e.symm _).trans θ).trans (cylinderMap e _)
          (R.cylinderIncl (OneBall.subset_left zero_lt_one one_lt_two) q) = q := by
      have h1 := bend_of_le hq
        ((BoundaryPart.whole R).collarHeight (e.symm (R.cylinderProj .unit q))).2.1
      have h2 : θ (cylinderMap e.symm _ (R.cylinderIncl
          (OneBall.subset_left zero_lt_one one_lt_two) q)) = cylinderMap e.symm _ q :=
        cylinder_ext (Subtype.ext (congrArg Prod.fst h1))
          (BoundaryPart.collar_ext (congrArg Prod.snd h1) rfl)
      exact (congrArg (cylinderMap e _) h2).trans (cylinder_ext rfl (e.apply_symm_apply _))
    refine ⟨((cylinderMap e.symm _).trans θ).trans (cylinderMap e _), fun y ↦ ?_, fun q hq ↦ ?_⟩
    · exact key (R.cylinderStart .unit y) (BoundaryPart.collarHeight _ _).2.1
    · obtain ⟨b, hb⟩ := hq
      have h : e.symm (R.cylinderProj .unit q) =
          collarMap R .unit (R.boundary.cylinderEnd _ b) := by
        rw [← hb, ← he, e.symm_apply_apply]
      exact key q (h ▸ (R.cylinderHeight .unit q).2.2)

end PLBlob.Manifold

end
