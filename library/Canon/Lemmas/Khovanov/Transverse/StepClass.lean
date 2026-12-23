/-
The isomorphisms of the transverse moves and Plamenevskaya's class.
-/
import Canon.Khovanov.Plamenevskaya
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Khovanov.Transverse.RelabellingMap
import Canon.Lemmas.Khovanov.Transverse.TriangleImage
import Canon.Lemmas.Khovanov.Transverse.TrianglePositionEquiv
import Canon.Lemmas.Khovanov.Transverse.WritheSubCircles

/-!
# The class along transverse moves

The isomorphism of a planar isotopy, of a positive curl, of a second move between parallel
strands or of a third move carries the class of the oriented resolution with all labels `x` to
plus or minus that of the other diagram.

## Main results

* `KhovanovB.IsTransverseStepMap.apply_allX`: the image of the class.
* `KhovanovB.IsTransverseInvarianceMap.apply_plamenevskayaChain`: the image of Plamenevskaya's
  class along a sequence of moves.
-/

open Diagram TensorProduct

namespace KhovanovB

section Position

variable {D' : PD} {o' : D'.Orientation}

variable {a b : D'.Dart} {a' : (D'.resolve b.1 true).Crossing}
  {o : ((D'.resolve b.1 true).resolve a' false).Orientation}

variable {j : ℤ}

/-- The map of a second move between parallel strands sends the oriented resolution with all
labels `x` to that with the bigon. -/
theorem IsParallelBigonPosition.image_allX (hpos : IsParallelBigonPosition D' o' a b a' o)
    (t : (EnhancedState D' → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ)) :
    let v := resolveIncl ℤ D' b.1 true (resolveIncl ℤ (D'.resolve b.1 true) a' false
      (Pi.single ⟨((D'.resolve b.1 true).resolve a' false).seifertResolution o,
        fun _ => true⟩ 1))
    v - t (differentialComponent ℤ D' a.1 v) =
      Pi.single ⟨D'.seifertResolution o', fun _ => true⟩ 1 := by
  obtain ⟨hab, hba, hoa, hob, hb, ha, ha', ho, hpar⟩ := hpos
  obtain ⟨hsb, hsa⟩ := PD.sign_of_parallel_bigon o' hab hba hoa hob hpar
  exact reidemeisterII_image_allX ℤ D'.isPlanar b.1 a.1 hb ha a' ha' o' o ho hsb hsa t

end Position

section Triangle

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {a b c : D.Crossing}
  {x y z : D.Dart} {f : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}

/-- A third move keeps the signs of corresponding crossings. -/
theorem sign_of_isOmega3At (hΨ : D.IsOmega3At D' x y z f r Ψ)
    (hout : ∀ k i, o'.out (f k, i + r k) = o.out (k, i)) (k : D.Crossing) :
    D'.sign o' (f k) = D.sign o k :=
  PD.sign_eq_of_rotate o o' k (f k) (r k) (fun t => hΨ.2.2.2.2.2.2.2.1 (k, t)) fun t => hout k t

/-- The oriented resolutions at a triangle correspond with the two crossings other than the
negative one exchanged. -/
theorem seifertResolution_of_trianglePosition (hpos : IsTrianglePosition D o a b c x y z)
    (hΨ : D.IsOmega3At D' x y z f r Ψ) (hout : ∀ k i, o'.out (f k, i + r k) = o.out (k, i))
    (k : D.Crossing) :
    D'.seifertResolution o' (f k) = D.seifertResolution o (Equiv.swap a b k) := by
  obtain ⟨-, -, -, hx, hyz, hox, hoy, hoz, hc⟩ := hpos
  obtain ⟨-, -, -, e1, e2, e3, -⟩ := id hΨ
  have hab := PD.sign_eq_sign_of_triangle o e1 e2 e3 hx hyz hox hoy hoz hc
  simp only [PD.seifertResolution, sign_of_isOmega3At hΨ hout]
  by_cases h1 : k = a
  · rw [h1, Equiv.swap_apply_left, hab]
  by_cases h2 : k = b
  · rw [h2, Equiv.swap_apply_right, hab]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end Triangle

variable {A B X Y : Σ D : PD, D.Orientation} {μ : HomologyIso X Y} {Φ : HomologyIso A B} {i j : ℤ}

/-- A map between relabellings carries the class to plus or minus the class if its middle
does. -/
theorem IsBetweenRelabellings.apply_allX (h : IsBetweenRelabellings μ Φ)
    (hμ : ∀ (q : shiftedCycles ℤ X.1 X.2 i j) (q' : shiftedCycles ℤ Y.1 Y.2 i j),
      q.1 = Pi.single ⟨X.1.seifertResolution X.2, fun _ => true⟩ 1 →
      q'.1 = Pi.single ⟨Y.1.seifertResolution Y.2, fun _ => true⟩ 1 →
        μ i j (cycleClass ℤ X.1 X.2 i j q) = cycleClass ℤ Y.1 Y.2 i j q')
    (z : shiftedCycles ℤ A.1 A.2 i j)
    (hz : z.1 = Pi.single ⟨A.1.seifertResolution A.2, fun _ => true⟩ 1)
    (z' : shiftedCycles ℤ B.1 B.2 i j)
    (hz' : z'.1 = Pi.single ⟨B.1.seifertResolution B.2, fun _ => true⟩ 1) :
    Φ i j (cycleClass ℤ A.1 A.2 i j z) = cycleClass ℤ B.1 B.2 i j z' ∨
      Φ i j (cycleClass ℤ A.1 A.2 i j z) = -cycleClass ℤ B.1 B.2 i j z' := by
  obtain ⟨ρ, ρ', hρ, hρ', rfl⟩ := h
  obtain ⟨hi, hj⟩ := eq_of_single_allX_mem_shiftedCycles (hz ▸ z.2)
  obtain ⟨hi', hj'⟩ := eq_of_single_allX_mem_shiftedCycles (hz' ▸ z'.2)
  have hX : (Pi.single ⟨X.1.seifertResolution X.2, fun _ => true⟩ 1 : EnhancedState X.1 → ℤ) ∈
      shiftedCycles ℤ X.1 X.2 i j := by
    rw [hi, hj, ← writhe_sub_numCircles_of_relabellingMap hρ]
    exact single_allX_mem_shiftedCycles ℤ X.2
  have hY : (Pi.single ⟨Y.1.seifertResolution Y.2, fun _ => true⟩ 1 : EnhancedState Y.1 → ℤ) ∈
      shiftedCycles ℤ Y.1 Y.2 i j := by
    rw [hi', hj', writhe_sub_numCircles_of_relabellingMap hρ']
    exact single_allX_mem_shiftedCycles ℤ Y.2
  show ρ' i j (μ i j (ρ i j (cycleClass ℤ A.1 A.2 i j z))) = _ ∨
    ρ' i j (μ i j (ρ i j (cycleClass ℤ A.1 A.2 i j z))) = _
  have h2 := hμ ⟨_, hX⟩ ⟨_, hY⟩ rfl rfl
  rcases hρ.apply_allX z hz ⟨_, hX⟩ rfl with h1 | h1 <;>
    rcases hρ'.apply_allX ⟨_, hY⟩ rfl z' hz' with h3 | h3 <;>
    simp [h1, h2, h3]

variable (z : shiftedCycles ℤ A.1 A.2 i j) (z' : shiftedCycles ℤ B.1 B.2 i j)

/-- The isomorphism of a positive curl carries the class to plus or minus the class. -/
theorem IsPositiveCurlMap.apply_allX (hΦ : IsPositiveCurlMap Φ)
    (hz : z.1 = Pi.single ⟨A.1.seifertResolution A.2, fun _ => true⟩ 1)
    (hz' : z'.1 = Pi.single ⟨B.1.seifertResolution B.2, fun _ => true⟩ 1) :
    Φ i j (cycleClass ℤ A.1 A.2 i j z) = cycleClass ℤ B.1 B.2 i j z' ∨
      Φ i j (cycleClass ℤ A.1 A.2 i j z) = -cycleClass ℤ B.1 B.2 i j z' := by
  obtain ⟨D', o', a, o, h, μ, -, hpos, hind, hbet⟩ := hΦ
  refine hbet.apply_allX (fun q q' hq hq' => (hind i j).2 q q' ⟨0, ?_⟩) z hz z' hz'
  rw [hq, hq', zero_tmul, zero_add]
  exact (single_allX_eq_resolveIncl_circleTensor ℤ h o' o hpos.2.2.2
    (PD.sign_eq_one_of_resolve_eq_addLoop h o')).symm

/-- The isomorphism of a second move carries the class to plus or minus the class. -/
theorem IsParallelBigonMap.apply_allX (hΦ : IsParallelBigonMap Φ)
    (hz : z.1 = Pi.single ⟨A.1.seifertResolution A.2, fun _ => true⟩ 1)
    (hz' : z'.1 = Pi.single ⟨B.1.seifertResolution B.2, fun _ => true⟩ 1) :
    Φ i j (cycleClass ℤ A.1 A.2 i j z) = cycleClass ℤ B.1 B.2 i j z' ∨
      Φ i j (cycleClass ℤ A.1 A.2 i j z) = -cycleClass ℤ B.1 B.2 i j z' := by
  obtain ⟨D', o', a, b, a', o, μ, -, hpos, hind, hbet⟩ := hΦ
  obtain ⟨rfl, -⟩ := eq_of_single_allX_mem_shiftedCycles (hz ▸ z.2)
  refine hbet.apply_allX (fun q q' hq hq' => (hind 0 j).2 q q' ?_) z hz z' hz'
  rw [bigonRelation]
  simp only [hq, hq', Int.negOnePow_zero, Units.val_one, one_smul]
  exact (hpos.image_allX _).symm

/-- The isomorphism of a third move carries the class to plus or minus the class. -/
theorem IsTriangleMap.apply_allX (hΦ : IsTriangleMap Φ)
    (hz : z.1 = Pi.single ⟨A.1.seifertResolution A.2, fun _ => true⟩ 1)
    (hz' : z'.1 = Pi.single ⟨B.1.seifertResolution B.2, fun _ => true⟩ 1) :
    Φ i j (cycleClass ℤ A.1 A.2 i j z) = cycleClass ℤ B.1 B.2 i j z' ∨
      Φ i j (cycleClass ℤ A.1 A.2 i j z) = -cycleClass ℤ B.1 B.2 i j z' := by
  obtain ⟨D, D', o, o', a, b, c, x, y, w, f, r, Ψ, b₁, a₂, μ, -, hpos, hf, -, hΨ, hout, hb₁, ha₂,
    hind, hbet⟩ := hΦ
  refine hbet.apply_allX (fun q q' hq hq' => (hind i j).2 q q' ?_) z hz z' hz'
  obtain ⟨J, -, hJ, -⟩ := exists_triangleEquiv_of_position hpos hf hΨ hout b₁ hb₁ a₂ ha₂ i j
  obtain ⟨-, -, -, -, -, -, -, -, hc⟩ := id hpos
  have hcψ : D.seifertResolution o c = true := by simp [PD.seifertResolution, hc]
  set ψ : EnhancedState D := ⟨D.seifertResolution o, fun _ => true⟩
  set ψ' : EnhancedState D' := ⟨D'.seifertResolution o', fun _ => true⟩
  -- change the identification at the class, where all labels are `x`
  set J' : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ) :=
    J + (LinearMap.proj ψ).smulRight (Pi.single ψ' 1 - J (Pi.single ψ 1)) with hJ'
  have hJψ : J' (Pi.single ψ 1) = Pi.single ψ' 1 := by simp [hJ']
  have hid : IsTriangleIdentification D D' a b c x y w f Ψ J' := by
    intro S hS
    by_cases hSψ : S = ψ
    · subst hSψ
      refine ⟨ψ', hJψ, fun k => ?_, fun u _ _ _ _ _ _ => ?_, fun l l' _ => ?_⟩
      · rw [if_pos hcψ]
        exact seifertResolution_of_trianglePosition hpos hΨ hout k
      · rw [EnhancedState.labelAt_allX, EnhancedState.labelAt_allX]
      · rw [EnhancedState.labelAt_allX, EnhancedState.labelAt_allX]
    · obtain ⟨S', hS', h⟩ := hJ S hS
      refine ⟨S', ?_, h⟩
      simp [hJ', hS', Pi.single_eq_of_ne (Ne.symm hSψ)]
  refine ⟨J', 0, Pi.single ψ 1, hid, Submodule.zero_mem _,
    single_allX_mem_range_resolveIncl ℤ o hc, ?_, ?_⟩
  · simp [hq, ψ]
  · simp [hq', hJψ, ψ']

/-- **One transverse move carries the class to plus or minus the class.** -/
theorem IsTransverseStepMap.apply_allX (hΦ : IsTransverseStepMap Φ)
    (hz : z.1 = Pi.single ⟨A.1.seifertResolution A.2, fun _ => true⟩ 1)
    (hz' : z'.1 = Pi.single ⟨B.1.seifertResolution B.2, fun _ => true⟩ 1) :
    Φ i j (cycleClass ℤ A.1 A.2 i j z) = cycleClass ℤ B.1 B.2 i j z' ∨
      Φ i j (cycleClass ℤ A.1 A.2 i j z) = -cycleClass ℤ B.1 B.2 i j z' := by
  rcases hΦ with h | h | h | h
  exacts [h.apply_allX z hz z' hz', h.apply_allX z z' hz hz', h.apply_allX z z' hz hz',
    h.apply_allX z z' hz hz']

section Composite

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (m - 1) × Bool)}

/-- A move or a reversed move carries the class to plus or minus the class. -/
theorem apply_allX_of_step {A B : Σ D : PD, D.Orientation} {g : HomologyIso A B}
    (hg : IsTransverseStepMap g ∨ IsTransverseStepMap g.symm) {i j : ℤ}
    (z : shiftedCycles ℤ A.1 A.2 i j)
    (hz : z.1 = Pi.single ⟨A.1.seifertResolution A.2, fun _ => true⟩ 1)
    (z' : shiftedCycles ℤ B.1 B.2 i j)
    (hz' : z'.1 = Pi.single ⟨B.1.seifertResolution B.2, fun _ => true⟩ 1) :
    g i j (cycleClass ℤ A.1 A.2 i j z) = cycleClass ℤ B.1 B.2 i j z' ∨
      g i j (cycleClass ℤ A.1 A.2 i j z) = -cycleClass ℤ B.1 B.2 i j z' := by
  rcases hg with h | h
  · exact h.apply_allX z z' hz hz'
  · rcases h.apply_allX z' z hz' hz with h1 | h1
    · left
      rw [← h1]
      exact (g i j).apply_symm_apply _
    · right
      rw [← neg_eq_iff_eq_neg.2 h1, map_neg]
      exact congrArg Neg.neg ((g i j).apply_symm_apply _)

/-- **The invariance isomorphisms carry Plamenevskaya's class to plus or minus that class.** -/
theorem IsTransverseInvarianceMap.apply_plamenevskayaChain {Φ}
    (hΦ : IsTransverseInvarianceMap w w' Φ) {j : ℤ}
    (h : plamenevskayaChain ℤ w ∈
      shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j)
    (h' : plamenevskayaChain ℤ w' ∈
      shiftedCycles ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j) :
    Φ 0 j (cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j ⟨_, h⟩) =
        cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j ⟨_, h'⟩ ∨
      Φ 0 j (cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j ⟨_, h⟩) =
        -cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j ⟨_, h'⟩ := by
  induction hΦ with
  | refl w => exact Or.inl rfl
  | @step m k w w' w'' f g hf hg ih =>
    have hj := (eq_of_single_allX_mem_shiftedCycles
      (D := Braid.closureDiagram w) (o := Braid.closureOrientation w) h).2
    rw [numCircles_seifertResolution_closureDiagram, ← writhe_sub_eq_of_invarianceMap hf] at hj
    have hmem : plamenevskayaChain ℤ w' ∈
        shiftedCycles ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j := by
      rw [hj]
      have h2 := single_allX_mem_shiftedCycles ℤ (Braid.closureOrientation w')
      rwa [numCircles_seifertResolution_closureDiagram] at h2
    show g 0 j (f 0 j _) = _ ∨ g 0 j (f 0 j _) = _
    rcases ih h hmem with h1 | h1 <;>
      rcases apply_allX_of_step hg ⟨_, hmem⟩ rfl ⟨_, h'⟩ rfl with h2 | h2 <;>
      simp [h1, h2]

end Composite

end KhovanovB
