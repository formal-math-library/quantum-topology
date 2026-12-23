/-
The cubes of three positive crossings of a diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdFamily
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly

/-!
# The cube of three crossings of a diagram

Three positive crossings among the local crossings of a split, the other local crossings being
smoothed, give a family of cubes over the outer choices: the corners are the state spaces and the
edges are the maps of the steps.  A splitting of the middle corner by natural maps makes them
natural cubes of a third move.

* `GlFoam.BraidCorner.mask`, `GlFoam.BraidCorner.choice`: a corner as a choice.
* `GlFoam.DrawnDiagram.cubeFamily`: the family of the cubes.
* `GlFoam.DrawnDiagram.isNaturalPart_of_steps`: natural maps between corners from maps that
  commute with the outer steps.
* `GlFoam.DrawnDiagram.CubeSplitting`: the maps that split the middle corner.
* `GlFoam.DrawnDiagram.CubeSplitting.isNatural`: they give natural cubes.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace BraidCorner

/-- The crossings with a thick edge at a corner, as a choice at the three crossings. -/
def mask : BraidCorner → Fin 3 → Fin 2
  | abc => ![1, 1, 1]
  | ab => ![1, 1, 0]
  | ac => ![1, 0, 1]
  | bc => ![0, 1, 1]
  | a => ![1, 0, 0]
  | b => ![0, 1, 0]
  | c => ![0, 0, 1]
  | none => ![0, 0, 0]

variable {q : ℕ} (ι : Fin 3 ↪ Fin q)

/-- A corner at three of `q` crossings, smoothing the others, as a choice. -/
noncomputable def choice (x : BraidCorner) : Fin q → Fin 2 :=
  Function.extend ι x.mask fun _ => 0

/-- The choice of a corner at one of the three crossings. -/
@[simp]
theorem choice_apply (x : BraidCorner) (i : Fin 3) : x.choice ι (ι i) = x.mask i :=
  ι.injective.extend_apply _ _ i

/-- The choice of a corner at the other crossings. -/
theorem choice_of_forall_ne (x : BraidCorner) {a : Fin q} (h : ∀ i, ι i ≠ a) : x.choice ι a = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi

/-- The thick edges at the three crossings are those at all. -/
theorem sum_choice (x : BraidCorner) (w : Fin q → ℤ) :
    ∑ a, w a * ((x.choice ι a : Fin 2) : ℤ) = ∑ i, w (ι i) * ((x.mask i : Fin 2) : ℤ) := by
  classical
  refine (Fintype.sum_of_injective ι ι.injective _ _ (fun a ha => ?_) fun i => ?_).symm
  · rw [x.choice_of_forall_ne ι fun i hi => ha ⟨i, hi⟩]
    simp
  · rw [choice_apply]

/-- The corner `y` is the corner `x` with the thick edge at `i` smoothed. -/
abbrev IsDrop (i : Fin 3) (x y : BraidCorner) : Prop :=
  x.mask i = 1 ∧ y.mask i = 0 ∧ ∀ j, j ≠ i → y.mask j = x.mask j

end BraidCorner

namespace StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ Λ' : Type} [Fintype Λ] [Fintype Λ']
  [DecidableEq Λ] [DecidableEq Λ']
  {M : O → Λ → Type} [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)]
  [∀ o l, Module k (M o l)]
  {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)]
  [∀ o l, Module k (M' o l)]
  {deg : Λ → ℤ} {part : ∀ o l, ℤ → Submodule k (M o l)}
  {deg' : Λ' → ℤ} {part' : ∀ o l, ℤ → Submodule k (M' o l)} {s : O → ℤ}
  {T : ∀ x y : O × Λ, M x.1 x.2 →ₗ[R] M y.1 y.2}
  {T' : ∀ x y : O × Λ', M' x.1 x.2 →ₗ[R] M' y.1 y.2}

/-- Families of components that correspond under isomorphisms are equivalent. -/
theorem equivalent_ofMatrix (σ : Λ' ≃ Λ) (φ : ∀ o l, M o (σ l) ≃ₗ[R] M' o l)
    (hdeg : ∀ l, deg (σ l) = deg' l)
    (hpart : ∀ o l j x, φ o l x ∈ part' o l j ↔ x ∈ part o (σ l) j)
    (hcomm : ∀ o o' l l' x,
      T' (o, l) (o', l') (φ o l x) = φ o' l' (T (o, σ l) (o', σ l') x)) :
    Equivalent (ofMatrix deg part s T) (ofMatrix deg' part' s T') := by
  let f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l := fun o =>
    LinearMap.pi fun l => (φ o l).toLinearMap.comp (LinearMap.proj (σ l))
  let g : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l := fun o =>
    ((LinearEquiv.piCongrLeft R (M o) σ).toLinearMap).comp
      (LinearMap.pi fun l => (φ o l).symm.toLinearMap.comp (LinearMap.proj l))
  have hg : ∀ o a l, g o a (σ l) = (φ o l).symm (a l) := fun o a l =>
    Equiv.piCongrLeft_apply_apply (M o) σ _ l
  have fg : ∀ o a, f o (g o a) = a := fun o a => funext fun l => by
    show φ o l (g o a (σ l)) = a l
    rw [hg, LinearEquiv.apply_symm_apply]
  have gf : ∀ o a, g o (f o a) = a := fun o a => funext fun m => by
    obtain ⟨l, rfl⟩ := σ.surjective m
    rw [hg]
    exact (φ o l).symm_apply_apply _
  have cs : ∀ o o' a, f o' ((ofMatrix deg part s T).step o o' a) =
      (ofMatrix deg' part' s T').step o o' (f o a) := fun o o' a => funext fun l => by
    show φ o' l (T (o, σ l) (o', σ l) (a (σ l))) = T' (o, l) (o', l) (φ o l (a (σ l)))
    rw [hcomm]
  have cd : ∀ o a, f o ((ofMatrix deg part s T).diff o a) =
      (ofMatrix deg' part' s T').diff o (f o a) := fun o a => funext fun l => by
    show φ o l ((ofMatrix deg part s T).diff o a (σ l)) = _
    rw [diff_ofMatrix_apply, diff_ofMatrix_apply, map_sum, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun m _ => ?_
    show φ o l (s o • T (o, σ m) (o, σ l) (a (σ m))) = s o • T' (o, m) (o, l) (φ o m (a (σ m)))
    rw [map_zsmul, hcomm]
  refine ⟨f, g, 0, 0, ⟨⟨fun o l l' x => ?_, cs⟩, ⟨fun o l' l x => ?_, ?_⟩, .zero, .zero⟩,
    ⟨cd, fun o a => ?_⟩, fun o a => by simp [gf], fun o a => by simp [fg]⟩
  · show (_ → φ o l' (Pi.single l x (σ l')) = 0) ∧
      ∀ j, x ∈ part o l j → φ o l' (Pi.single l x (σ l')) ∈ part' o l' j
    by_cases h : σ l' = l
    · subst h
      rw [Pi.single_eq_same]
      exact ⟨fun hne => absurd (show deg' l' = deg (σ l') + 0 by rw [hdeg, add_zero]) hne,
        fun j hj => (hpart o l' j x).2 hj⟩
    · rw [Pi.single_eq_of_ne h, map_zero]
      exact ⟨fun _ => rfl, fun j _ => Submodule.zero_mem _⟩
  · obtain ⟨m, rfl⟩ := σ.surjective l
    show (_ → g o (Pi.single l' x) (σ m) = 0) ∧
      ∀ j, x ∈ part' o l' j → g o (Pi.single l' x) (σ m) ∈ part o (σ m) j
    rw [hg]
    by_cases h : m = l'
    · subst h
      rw [Pi.single_eq_same]
      exact ⟨fun hne => absurd (show deg (σ m) = deg' m + 0 by rw [hdeg, add_zero]) hne,
        fun j hj => (hpart o m j _).1 (by rwa [LinearEquiv.apply_symm_apply])⟩
    · rw [Pi.single_eq_of_ne h, map_zero]
      exact ⟨fun _ => rfl, fun j _ => Submodule.zero_mem _⟩
  · intro o o' a
    rw [← gf o' ((ofMatrix deg part s T).step o o' (g o a)), cs, fg]
  · rw [← gf o ((ofMatrix deg part s T).diff o (g o a)), cd, fg]

end StateFamily

namespace DrawnDiagram

variable {p q : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) (ι : Fin 3 ↪ Fin q) (N : ℕ) (k : Type) [CommRing k]

/-- The state space at a corner. -/
abbrev CornerSpace (o : Fin p → Fin 2) (x : BraidCorner) : Type :=
  StateSpace N k (D.resolution (splitState hD e (o, x.choice ι)))

/-- The cubes over the outer choices. -/
noncomputable def cubeFamily : StateFamily k (SymPoly N k) (CornerSpace hD e ι N k) :=
  StateFamily.ofMatrix BraidCorner.height
    (fun o x j => StateSpace.part N k (D.resolution (splitState hD e (o, x.choice ι)))
      (j - D.stateShift N (splitState hD e (o, x.choice ι))))
    outerParity fun x y => splitTransition hD e N k (x.1, x.2.choice ι) (y.1, y.2.choice ι)

/-- The step of the family between outer choices at one corner. -/
noncomputable def cubeStep (o o' : Fin p → Fin 2) (x : BraidCorner) :
    CornerSpace hD e ι N k o x →ₗ[SymPoly N k] CornerSpace hD e ι N k o' x :=
  splitTransition hD e N k (o, x.choice ι) (o', x.choice ι)

/-- The differential of the family at a corner. -/
theorem cubeFamily_diff_apply (o : Fin p → Fin 2) (a : ∀ x, CornerSpace hD e ι N k o x)
    (y : BraidCorner) :
    (cubeFamily hD e ι N k).diff o a y =
      ∑ x : BraidCorner,
        outerParity o • splitTransition hD e N k (o, x.choice ι) (o, y.choice ι) (a x) := by
  rw [cubeFamily, StateFamily.diff_ofMatrix_apply]

open Classical in
/-- Maps between corners that keep the degrees and commute with the steps at the outer crossings
are natural. -/
theorem isNaturalPart_of_steps {ι' : Fin 3 ↪ Fin q} {x y : BraidCorner}
    (φ : ∀ o, CornerSpace hD e ι N k o x →ₗ[SymPoly N k] CornerSpace hD e ι' N k o y)
    (hpart : ∀ o j a, a ∈ (cubeFamily hD e ι N k).part o x j →
      φ o a ∈ (cubeFamily hD e ι' N k).part o y j)
    (hcomm : ∀ (c : Fin p) (o o' : Fin p → Fin 2)
      (h : D.IsStepAt (e (.inl c)) (splitState hD e (o, x.choice ι))
        (splitState hD e (o', x.choice ι)))
      (h' : D.IsStepAt (e (.inl c)) (splitState hD e (o, y.choice ι'))
        (splitState hD e (o', y.choice ι'))) (a : CornerSpace hD e ι N k o x),
      φ o' (StateSpace.foamMap N k (D.stepFoam h) a) =
        StateSpace.foamMap N k (D.stepFoam h') (φ o a)) :
    BraidCorner.IsNaturalPart (cubeFamily hD e ι N k) (cubeFamily hD e ι' N k)
      (cubeStep hD e ι N k) (cubeStep hD e ι' N k) φ := by
  refine ⟨hpart, fun o o' a => ?_⟩
  show φ o' (splitTransition hD e N k (o, _) (o', _) a) =
    splitTransition hD e N k (o, _) (o', _) (φ o a)
  by_cases hs : ∃ c, D.IsStepAt (e (.inl c)) (splitState hD e (o, x.choice ι))
      (splitState hD e (o', x.choice ι))
  · obtain ⟨c, hc⟩ := hs
    have hc' : D.IsStepAt (e (.inl c)) (splitState hD e (o, y.choice ι'))
        (splitState hD e (o', y.choice ι')) :=
      (isStepAt_outer_iff hD e).2 ((isStepAt_outer_iff hD e).1 hc)
    rw [splitTransition_outer hD e hc, splitTransition_outer hD e hc', LinearMap.smul_apply,
      LinearMap.smul_apply, map_zsmul]
    exact congrArg (outerSign c o • ·) (hcomm c o o' hc hc' a)
  · have hx : splitTransition hD e N k (o, x.choice ι) (o', x.choice ι) = 0 :=
      splitTransition_eq_zero hD e fun b hb => hs ⟨b, hb⟩
    have hy : splitTransition hD e N k (o, y.choice ι') (o', y.choice ι') = 0 :=
      splitTransition_eq_zero hD e fun b hb =>
        hs ⟨b, (isStepAt_outer_iff hD e).2 ((isStepAt_outer_iff hD e).1 hb)⟩
    simp only [hx, hy, LinearMap.zero_apply]
    exact LinearMap.map_zero _

variable {hD e ι} (hpos : ∀ i, D.IsPositive (e (.inr (ι i))))
  {o : Fin p → Fin 2} {x y : BraidCorner} {i : Fin 3}

include hpos

/-- An edge of the cube is a step. -/
theorem isStepAt_drop (h : BraidCorner.IsDrop i x y) :
    D.IsStepAt (e (.inr (ι i))) (splitState hD e (o, x.choice ι))
      (splitState hD e (o, y.choice ι)) := by
  refine ⟨fun d hd => Fin.ext ?_, ?_⟩
  · obtain ⟨b | a, rfl⟩ := e.surjective d <;> rw [val_splitState, val_splitState]
    · rfl
    · refine congrArg Fin.val ?_
      show y.choice ι a = x.choice ι a
      by_cases ha : ∃ j, ι j = a
      · obtain ⟨j, rfl⟩ := ha
        rw [BraidCorner.choice_apply, BraidCorner.choice_apply]
        exact h.2.2 j fun hj => hd (by rw [hj])
      · rw [BraidCorner.choice_of_forall_ne ι y (not_exists.1 ha),
          BraidCorner.choice_of_forall_ne ι x (not_exists.1 ha)]
  · rw [if_pos (hpos i), val_splitState, val_splitState]
    simp [h.1, h.2.1]


/-- The map of an edge of the cube, without sign. -/
noncomputable def cubeMap (h : BraidCorner.IsDrop i x y) :
    CornerSpace hD e ι N k o x →ₗ[SymPoly N k] CornerSpace hD e ι N k o y :=
  StateSpace.foamMap N k (D.stepFoam (isStepAt_drop hpos h))

/-- The squares of the cube commute. -/
theorem cubeMap_comm {i' : Fin 3} {z w : BraidCorner} (hi : i ≠ i')
    (h : BraidCorner.IsDrop i x y) (h' : BraidCorner.IsDrop i' y w)
    (g : BraidCorner.IsDrop i' x z) (g' : BraidCorner.IsDrop i z w)
    (a : CornerSpace hD e ι N k o x) :
    cubeMap N k hpos h' (cubeMap N k hpos h a) = cubeMap N k hpos g' (cubeMap N k hpos g a) :=
  LinearMap.congr_fun (foamMap_stepFoam_comm N k
    (fun hh => hi (ι.injective (Sum.inr.inj (e.injective hh))))
    (isStepAt_drop hpos h) (isStepAt_drop hpos h') (isStepAt_drop hpos g) (isStepAt_drop hpos g')) a

/-- The part of the differential along an edge has the sign of the crossings before it. -/
theorem outerParity_smul_splitTransition (h : BraidCorner.IsDrop i x y)
    (a : CornerSpace hD e ι N k o x) :
    outerParity o • splitTransition hD e N k (o, x.choice ι) (o, y.choice ι) a =
      outerSign (ι i) (x.choice ι) • cubeMap N k hpos h a := by
  rw [cubeMap, splitTransition, transition_of_step N k (isStepAt_drop hpos h), smul_smul,
    LinearMap.smul_apply, smul_smul, stepSign_inner hD e (isStepAt_drop hpos h)]

/-- Corners that are no edge have no part of the differential. -/
theorem splitTransition_cube_eq_zero
    (h : ∀ i, ¬ BraidCorner.IsDrop i x y) :
    splitTransition hD e N k (o, x.choice ι) (o, y.choice ι) = 0 := by
  rw [splitTransition, transition_eq_zero N k fun c hc => ?_, smul_zero]
  obtain ⟨b | a, rfl⟩ := e.surjective c
  · exact (splitState_step hD e hc).2 rfl
  · obtain ⟨h₁, h₂⟩ := splitState_step hD e hc
    by_cases ha : ∃ j, ι j = a
    · obtain ⟨j, rfl⟩ := ha
      have hj := hc.2
      rw [if_pos (hpos j), val_splitState, val_splitState] at hj
      simp only [Sum.elim_inr, BraidCorner.choice_apply] at hj
      refine h j ⟨Fin.ext (by simp only [Fin.val_one]; omega),
        Fin.ext (by simp only [Fin.val_zero]; omega), fun j' hj' => ?_⟩
      have := h₁ (.inr (ι j')) fun hh => hj' (ι.injective (Sum.inr.inj hh))
      simpa using this
    · refine h₂ ?_
      show y.choice ι a = x.choice ι a
      rw [BraidCorner.choice_of_forall_ne ι y (not_exists.1 ha),
        BraidCorner.choice_of_forall_ne ι x (not_exists.1 ha)]

open Classical in
/-- An edge of the cube is natural. -/
theorem isNaturalPart_cubeMap (h : BraidCorner.IsDrop i x y) :
    BraidCorner.IsNaturalPart (cubeFamily hD e ι N k) (cubeFamily hD e ι N k)
      (cubeStep hD e ι N k) (cubeStep hD e ι N k)
      fun o => cubeMap (o := o) N k hpos h := by
  refine isNaturalPart_of_steps hD e ι N k _ (fun o j a ha => ?_) fun c o o' hs hs' a => ?_
  · have hm := D.transition_mem_part k N (splitState hD e (o, x.choice ι))
      (splitState hD e (o, y.choice ι)) ha
    rw [transition_of_step N k (isStepAt_drop hpos h), LinearMap.smul_apply] at hm
    have hu := zsmul_mem hm (D.stepSign (e (.inr (ι i))) (splitState hD e (o, x.choice ι)))
    rw [smul_smul, DrawnDiagram.stepSign, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul] at hu
    exact hu
  · exact LinearMap.congr_fun (foamMap_stepFoam_comm N k
      (fun hh => Sum.inl_ne_inr (e.injective hh)) hs (isStepAt_drop hpos h)
      (isStepAt_drop hpos h) hs') a

variable (hord : StrictMono ι)

include hord in
omit hpos in
/-- The sign at one of the three crossings counts the thick edges at those before it. -/
theorem outerSign_choice (x : BraidCorner) (i : Fin 3) :
    outerSign (ι i) (x.choice ι) =
      (((∑ j, if j < i then ((x.mask j : Fin 2) : ℤ) else 0).negOnePow : ℤˣ) : ℤ) := by
  have h := x.sum_choice ι fun a => if a < ι i then 1 else 0
  simp only [ite_mul, one_mul, zero_mul, hord.lt_iff_lt] at h
  rw [outerSign, h]

open BraidCorner in
omit hpos in
/-- The sum over the corners. -/
theorem sum_corner {A : Type} [AddCommMonoid A] (f : BraidCorner → A) : ∑ l, f l =
    f abc + (f ab + (f ac + (f bc + (f .a + (f .b + (f .c + (f .none + 0))))))) :=
  rfl

/-- The differential has no part between corners that are no edge. -/
theorem cube_part_eq_zero (h : ∀ i, ¬ BraidCorner.IsDrop i x y) (a : CornerSpace hD e ι N k o x) :
    outerParity o • splitTransition hD e N k (o, x.choice ι) (o, y.choice ι) a = 0 := by
  rw [splitTransition_cube_eq_zero N k hpos h, LinearMap.zero_apply, smul_zero]

include hord in
/-- The part of the differential along an edge. -/
theorem cube_part_edge (h : BraidCorner.IsDrop i x y) (u : ℤˣ)
    (hu : (∑ j, if j < i then ((x.mask j : Fin 2) : ℤ) else 0).negOnePow = u)
    (a : CornerSpace hD e ι N k o x) :
    outerParity o • splitTransition hD e N k (o, x.choice ι) (o, y.choice ι) a =
      (u : ℤ) • cubeMap N k hpos h a := by
  rw [outerParity_smul_splitTransition N k hpos h, outerSign_choice hord, hu]

variable (o) (a : ∀ x, CornerSpace hD e ι N k o x)

open BraidCorner in
include hord in
/-- The differential into the four upper corners. -/
theorem cubeFamily_diff_upper :
    (cubeFamily hD e ι N k).diff o a abc = 0 ∧
      (cubeFamily hD e ι N k).diff o a ab =
        cubeMap N k hpos (show IsDrop 2 abc ab by decide) (a abc) ∧
      (cubeFamily hD e ι N k).diff o a ac =
        -cubeMap N k hpos (show IsDrop 1 abc ac by decide) (a abc) ∧
      (cubeFamily hD e ι N k).diff o a bc =
        cubeMap N k hpos (show IsDrop 0 abc bc by decide) (a abc) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [cubeFamily_diff_apply, sum_corner]
  · simp (discharger := decide) only [cube_part_eq_zero N k hpos, add_zero]
  · simp (discharger := decide) only [cube_part_eq_zero N k hpos, add_zero,
      cube_part_edge N k hpos hord (show IsDrop 2 abc ab by decide) 1 (by decide), Units.val_one,
      one_smul]
  · simp (discharger := decide) only [cube_part_eq_zero N k hpos, add_zero,
      cube_part_edge N k hpos hord (show IsDrop 1 abc ac by decide) (-1) (by decide),
      Units.val_neg, Units.val_one, neg_smul, one_smul]
  · simp (discharger := decide) only [cube_part_eq_zero N k hpos, add_zero,
      cube_part_edge N k hpos hord (show IsDrop 0 abc bc by decide) 1 (by decide), Units.val_one,
      one_smul]

open BraidCorner in
include hord in
/-- The differential into the three lower corners. -/
theorem cubeFamily_diff_lower :
    (cubeFamily hD e ι N k).diff o a .a =
        -cubeMap N k hpos (show IsDrop 1 ab .a by decide) (a ab) -
          cubeMap N k hpos (show IsDrop 2 ac .a by decide) (a ac) ∧
      (cubeFamily hD e ι N k).diff o a .b =
        cubeMap N k hpos (show IsDrop 0 ab .b by decide) (a ab) -
          cubeMap N k hpos (show IsDrop 2 bc .b by decide) (a bc) ∧
      (cubeFamily hD e ι N k).diff o a .c =
        cubeMap N k hpos (show IsDrop 0 ac .c by decide) (a ac) +
          cubeMap N k hpos (show IsDrop 1 bc .c by decide) (a bc) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [cubeFamily_diff_apply, sum_corner]
  · simp (discharger := decide) only [cube_part_eq_zero N k hpos, add_zero, zero_add,
      cube_part_edge N k hpos hord (show IsDrop 1 ab .a by decide) (-1) (by decide),
      cube_part_edge N k hpos hord (show IsDrop 2 ac .a by decide) (-1) (by decide),
      Units.val_neg, Units.val_one, neg_smul, one_smul, sub_eq_add_neg]
  · simp (discharger := decide) only [cube_part_eq_zero N k hpos, add_zero, zero_add,
      cube_part_edge N k hpos hord (show IsDrop 0 ab .b by decide) 1 (by decide),
      cube_part_edge N k hpos hord (show IsDrop 2 bc .b by decide) (-1) (by decide),
      Units.val_neg, Units.val_one, neg_smul, one_smul, sub_eq_add_neg]
  · simp (discharger := decide) only [cube_part_eq_zero N k hpos, add_zero, zero_add,
      cube_part_edge N k hpos hord (show IsDrop 0 ac .c by decide) 1 (by decide),
      cube_part_edge N k hpos hord (show IsDrop 1 bc .c by decide) 1 (by decide),
      Units.val_one, one_smul]

open BraidCorner in
include hord in
/-- The differential into the bottom. -/
theorem cubeFamily_diff_bottom :
    (cubeFamily hD e ι N k).diff o a .none =
      cubeMap N k hpos (show IsDrop 0 .a .none by decide) (a .a) +
          cubeMap N k hpos (show IsDrop 1 .b .none by decide) (a .b) +
        cubeMap N k hpos (show IsDrop 2 .c .none by decide) (a .c) := by
  rw [cubeFamily_diff_apply, sum_corner]
  simp (discharger := decide) only [cube_part_eq_zero N k hpos, add_zero, zero_add,
    cube_part_edge N k hpos hord (show IsDrop 0 .a .none by decide) 1 (by decide),
    cube_part_edge N k hpos hord (show IsDrop 1 .b .none by decide) 1 (by decide),
    cube_part_edge N k hpos hord (show IsDrop 2 .c .none by decide) 1 (by decide),
    Units.val_one, one_smul, add_assoc]

open BraidCorner in
/-- A splitting of the middle corner of the cubes by natural maps. -/
structure CubeSplitting where
  /-- The part over the first crossing. -/
  G : ∀ o, CornerSpace hD e ι N k o .a →ₗ[SymPoly N k] CornerSpace hD e ι N k o .ac
  /-- The part under all three. -/
  H : ∀ o, CornerSpace hD e ι N k o .ac →ₗ[SymPoly N k] CornerSpace hD e ι N k o .abc
  /-- `G` is a section of the step at the last crossing. -/
  acC_G : ∀ o a, cubeMap N k hpos (show IsDrop 2 ac .a by decide) (G o a) = a
  /-- `H` vanishes on the part over the first crossing. -/
  H_G : ∀ o a, H o (G o a) = 0
  /-- `H` is a retraction of the step at the middle crossing on its image. -/
  H_abcB_H : ∀ o a, H o (cubeMap N k hpos (show IsDrop 1 abc ac by decide) (H o a)) = H o a
  /-- The parts make up the middle corner. -/
  complete : ∀ o a,
    a - G o (cubeMap N k hpos (show IsDrop 2 ac .a by decide) a) -
      cubeMap N k hpos (show IsDrop 1 abc ac by decide) (H o a) +
      G o (cubeMap N k hpos (show IsDrop 2 ac .a by decide)
        (cubeMap N k hpos (show IsDrop 1 abc ac by decide) (H o a))) = 0
  /-- Both are natural. -/
  natural : IsNaturalPart (cubeFamily hD e ι N k) (cubeFamily hD e ι N k)
      (cubeStep hD e ι N k) (cubeStep hD e ι N k) G ∧
    IsNaturalPart (cubeFamily hD e ι N k) (cubeFamily hD e ι N k)
      (cubeStep hD e ι N k) (cubeStep hD e ι N k) H

namespace CubeSplitting

variable {N k} {hpos} (S : CubeSplitting N k hpos)

open BraidCorner in
/-- The cube over an outer choice. -/
noncomputable def cube (o : Fin p → Fin 2) :
    BraidCube.Over (SymPoly N k) (CornerSpace hD e ι N k) o where
  abcA := cubeMap N k hpos (show IsDrop 0 abc bc by decide)
  abcB := cubeMap N k hpos (show IsDrop 1 abc ac by decide)
  abcC := cubeMap N k hpos (show IsDrop 2 abc ab by decide)
  abA := cubeMap N k hpos (show IsDrop 0 ab b by decide)
  abB := cubeMap N k hpos (show IsDrop 1 ab .a by decide)
  acA := cubeMap N k hpos (show IsDrop 0 ac c by decide)
  acC := cubeMap N k hpos (show IsDrop 2 ac .a by decide)
  bcB := cubeMap N k hpos (show IsDrop 1 bc c by decide)
  bcC := cubeMap N k hpos (show IsDrop 2 bc b by decide)
  aA := cubeMap N k hpos (show IsDrop 0 .a .none by decide)
  bB := cubeMap N k hpos (show IsDrop 1 .b .none by decide)
  cC := cubeMap N k hpos (show IsDrop 2 .c .none by decide)
  G := S.G o
  H := S.H o
  square_top := ⟨fun a => cubeMap_comm N k hpos (by decide) _ _ _ _ a,
    fun a => cubeMap_comm N k hpos (by decide) _ _ _ _ a,
    fun a => cubeMap_comm N k hpos (by decide) _ _ _ _ a⟩
  square_bot := ⟨fun a => cubeMap_comm N k hpos (by decide) _ _ _ _ a,
    fun a => cubeMap_comm N k hpos (by decide) _ _ _ _ a,
    fun a => cubeMap_comm N k hpos (by decide) _ _ _ _ a⟩
  acC_G := S.acC_G o
  acA_G a := by
    rw [cubeMap_comm N k hpos (show (0 : Fin 3) ≠ 2 by decide) _ _
      (show IsDrop 2 ac .a by decide) (show IsDrop 0 .a .none by decide), S.acC_G]
  H_G := S.H_G o
  H_abcB_H := S.H_abcB_H o
  complete := S.complete o

open BraidCorner in
include hord in
/-- **The cubes of three crossings.**  With a natural splitting of the middle corner they are
natural cubes of a third move. -/
theorem isNatural :
    BraidCube.IsNatural (cubeFamily hD e ι N k) (cubeStep hD e ι N k) S.cube where
  step_apply o o' a l := rfl
  deg_eq _ := rfl
  diff_eq o a := by
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆, h₇⟩, h₈⟩ :=
      And.intro (cubeFamily_diff_upper N k hpos o hord a)
        (And.intro (cubeFamily_diff_lower N k hpos o hord a)
          (cubeFamily_diff_bottom N k hpos o hord a))
    exact Prod.ext h₁ (Prod.ext (Prod.ext h₂ (Prod.ext h₃ h₄))
      (Prod.ext (Prod.ext h₅ (Prod.ext h₆ h₇)) h₈))
  steps := ⟨isNaturalPart_cubeMap N k hpos (by decide), isNaturalPart_cubeMap N k hpos (by decide),
    isNaturalPart_cubeMap N k hpos (by decide), isNaturalPart_cubeMap N k hpos (by decide)⟩
  split := S.natural

end CubeSplitting

end DrawnDiagram

end GlFoam
