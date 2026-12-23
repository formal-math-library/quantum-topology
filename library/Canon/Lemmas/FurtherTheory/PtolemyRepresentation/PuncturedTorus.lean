/-
A Dehn twist of the once punctured torus in Penner's representation.
-/
import Canon.Lemmas.FurtherTheory.PtolemyRepresentation.MappingClass
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Mathlib.Data.Nat.Fib.Basic

/-!
# A Dehn twist in Penner's representation

The once punctured torus is cut into two ideal triangles by a meridian, a longitude and a diagonal.
A Dehn twist takes the numbers `p, q, r` on these arcs to `p, r, (p² + r²) / q`.  Its powers take
`1, 1, 1` to Fibonacci numbers, so Penner's representation has infinite image.

## Main definitions

* `FurtherTheory.PtolemyRepresentation.torusTwist`: the twist.

## Main results

* `FurtherTheory.PtolemyRepresentation.isPtolemyComposite_torusTwist_iff`: the twist in numbers.
* `FurtherTheory.PtolemyRepresentation.torusTwist_pow`: its powers give Fibonacci numbers.
-/

open Set Surface Teichmuller Teichmuller.IsotopyClass

noncomputable section

namespace FurtherTheory.PtolemyRepresentation

section Weights

variable {S : Type*} [TopologicalSpace S]

/-- Two weighted families are equal when they have the same classes with the same numbers. -/
theorem ext_weightValue {a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}} (h : a.1 = b.1)
    (hv : ∀ c ∈ a.1, weightValue a c = weightValue b c) : a = b := by
  obtain ⟨σ, x⟩ := a
  obtain ⟨τ, y⟩ := b
  obtain rfl : σ = τ := h
  refine congrArg (Sigma.mk σ) (funext fun c => Subtype.ext ?_)
  have := hv c c.2
  rwa [weightValue, weightValue, dif_pos c.2, dif_pos c.2] at this

/-- Numbers on a list of classes. -/
def listWeights {E : Type*} (c : E → IsotopyClass S) (w : E → {x : ℝ // 0 < x}) :
    Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x} :=
  ⟨range c, fun d => w d.2.choose⟩

/-- The number on each member of a list of distinct classes. -/
theorem weightValue_listWeights {E : Type*} {c : E → IsotopyClass S} (hc : Function.Injective c)
    (w : E → {x : ℝ // 0 < x}) (e : E) : weightValue (listWeights c w) (c e) = w e := by
  rw [weightValue, dif_pos (show c e ∈ (listWeights c w).1 from ⟨e, rfl⟩)]
  exact congrArg (fun i => (w i : ℝ)) (hc (Exists.choose_spec (⟨e, rfl⟩ : c e ∈ range c)))

/-- Numbers on a list of distinct classes are determined by the weighted family. -/
theorem listWeights_injective {E : Type*} {c : E → IsotopyClass S} (hc : Function.Injective c) :
    Function.Injective (listWeights c) := fun v w h => funext fun e => Subtype.ext <| by
  rw [← weightValue_listWeights hc, h, weightValue_listWeights hc]

/-- The image of a weighted list of classes. -/
theorem mapWeights_listWeights {E : Type*} {c : E → IsotopyClass S} (hc : Function.Injective c)
    (w : E → {x : ℝ // 0 < x}) (m : S ≃ₜ S) :
    mapWeights m (listWeights c w) = listWeights (IsotopyClass.map m ∘ c) w := by
  have hm : Function.Injective (IsotopyClass.map m ∘ c) :=
    (Function.LeftInverse.injective (map_symm_map m)).comp hc
  refine ext_weightValue ?_ fun d hd => ?_
  · rw [mapWeights_fst]
    exact (range_comp _ _).symm
  · rw [mapWeights_fst] at hd
    obtain ⟨_, ⟨e, rfl⟩, rfl⟩ := hd
    rw [weightValue_mapWeights, weightValue_listWeights hc]
    exact (weightValue_listWeights hm w e).symm

/-- A weighted list of distinct classes in another order. -/
theorem listWeights_comp_equiv {E : Type*} {c : E → IsotopyClass S} (hc : Function.Injective c)
    (w : E → {x : ℝ // 0 < x}) (π : E ≃ E) : listWeights (c ∘ π) (w ∘ π) = listWeights c w := by
  refine ext_weightValue (π.surjective.range_comp c) ?_
  rintro _ ⟨e, rfl⟩
  rw [weightValue_listWeights (hc.comp π.injective)]
  exact (weightValue_listWeights hc w (π e)).symm

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The edges of an ideal triangulation of a punctured surface are pairwise not isotopic. -/
theorem injective_mk_edgeSet {F E : Type*} (hS : IsPuncturedSurface ι g n)
    (T : IdealTriangulation S F E) : Function.Injective fun e => IsotopyClass.mk (T.edgeSet e) := by
  classical
  intro e e' h
  obtain ⟨-, -, -, Φ, hΦ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS T
  by_contra hne
  let v : E → {r : ℝ // 0 < r} := fun i => if i = e then ⟨2, two_pos⟩ else ⟨1, one_pos⟩
  have he := hΦ (Φ.symm v) e
  rw [DecoratedSpace.signedLength_eq_of_mk_eq hS (Φ.symm v) h, ← hΦ (Φ.symm v) e',
    Φ.apply_symm_apply] at he
  simp [v, Ne.symm hne] at he

end Weights

/-- The torus with one point removed is a surface of genus one with one puncture. -/
theorem isPuncturedSurface_puncturedTorus :
    IsPuncturedSurface (Subtype.val : puncturedTorus → Circle × Circle) 1 1 := by
  have hrange : (range (Subtype.val : puncturedTorus → Circle × Circle))ᶜ = {1} := by
    ext z
    simp [puncturedTorus]
  exact ⟨isOfType_of_homeomorph_standard torusHomeomorphStandard,
    puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
    by rw [hrange]; exact finite_singleton _, by rw [hrange, ncard_singleton]⟩

/-- The Dehn twist `(z, w) ↦ (z / w, w)` of the once punctured torus. -/
def torusTwist : puncturedTorus ≃ₜ puncturedTorus :=
  Homeomorph.subtype
    { toFun := fun z => (z.1 * z.2⁻¹, z.2)
      invFun := fun z => (z.1 * z.2, z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun z => not_congr <| by
        change z = 1 ↔ (z.1 * z.2⁻¹, z.2) = 1
        rw [Prod.ext_iff, Prod.mk_eq_one]
        exact ⟨fun ⟨h, h'⟩ => ⟨by rw [h, h']; simp, h'⟩, fun ⟨h, h'⟩ => ⟨by simpa [h'] using h, h'⟩⟩

/-- The quarter turn `(z, w) ↦ (w⁻¹, z)` of the once punctured torus. -/
def torusTurn : puncturedTorus ≃ₜ puncturedTorus :=
  Homeomorph.subtype
    { toFun := fun z => (z.2⁻¹, z.1)
      invFun := fun z => (z.2, z.1⁻¹)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun z => not_congr <| by
        change z = 1 ↔ (z.2⁻¹, z.1) = 1
        rw [Prod.ext_iff, Prod.mk_eq_one, inv_eq_one, and_comm]
        rfl

/-- The arc of the diagonal `w = z⁻¹` which is not an edge of the triangulation. -/
def torusDiagonal : Set puncturedTorus :=
  {p | (p : Circle × Circle).1 * (p : Circle × Circle).2 = 1}

/-- The edges of the triangulation of the torus. -/
def torusArc (e : Fin 3) : IsotopyClass puncturedTorus :=
  IsotopyClass.mk (IdealTriangulation.puncturedTorus.edgeSet e)

/-- The meridian, the longitude and the other diagonal. -/
def torusArc' : Fin 3 → IsotopyClass puncturedTorus :=
  ![torusArc 0, torusArc 1, IsotopyClass.mk torusDiagonal]

/-- The quarter turn carries the meridian to the longitude. -/
theorem torusTurn_edgeSet_zero : torusTurn '' IdealTriangulation.puncturedTorus.edgeSet 0 =
    IdealTriangulation.puncturedTorus.edgeSet 1 := by
  rw [IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    Homeomorph.image_eq_preimage_symm]
  ext p
  exact inv_eq_one

/-- The quarter turn carries the longitude to the meridian. -/
theorem torusTurn_edgeSet_one : torusTurn '' IdealTriangulation.puncturedTorus.edgeSet 1 =
    IdealTriangulation.puncturedTorus.edgeSet 0 := by
  rw [IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    Homeomorph.image_eq_preimage_symm]
  rfl

/-- The quarter turn exchanges the diagonals. -/
theorem torusTurn_edgeSet_two : torusTurn '' IdealTriangulation.puncturedTorus.edgeSet 2 =
    torusDiagonal := by
  rw [IdealTriangulation.puncturedTorus_edgeSet_two, Homeomorph.image_eq_preimage_symm]
  ext p
  change (p : Circle × Circle).2 = (p : Circle × Circle).1⁻¹ ↔
    (p : Circle × Circle).1 * (p : Circle × Circle).2 = 1
  rw [eq_inv_iff_mul_eq_one, mul_comm]

/-- The triangulation by the meridian, the longitude and the other diagonal. -/
def turnedTorus : IdealTriangulation puncturedTorus (Fin 2) (Fin 3) :=
  (IdealTriangulation.puncturedTorus.congr torusTurn).relabel (Equiv.swap 0 1)

/-- The edges of the turned triangulation. -/
theorem turnedTorus_edgeSet : turnedTorus.edgeSet =
    ![IdealTriangulation.puncturedTorus.edgeSet 0, IdealTriangulation.puncturedTorus.edgeSet 1,
      torusDiagonal] := by
  have h : ∀ e, turnedTorus.edgeSet (Equiv.swap 0 1 e) =
      torusTurn '' IdealTriangulation.puncturedTorus.edgeSet e := fun e =>
    (IdealTriangulation.relabel_edgeSet _ _ e).trans (IdealTriangulation.congr_edgeSet _ _ e)
  funext e
  fin_cases e
  · exact (h 1).trans torusTurn_edgeSet_one
  · exact (h 0).trans torusTurn_edgeSet_zero
  · exact (h 2).trans torusTurn_edgeSet_two

/-- A point of a face lies on the other diagonal when its coordinates in the square add to `1`. -/
theorem faceMap_mem_torusDiagonal (f : Fin 2) (x : idealTriangle)
    (h : ((IdealTriangulation.unitSquareMap f (toSimplex x)).1 : ℝ) +
      (IdealTriangulation.unitSquareMap f (toSimplex x)).2 = 1) :
    IdealTriangulation.puncturedTorus.faceMap f x ∈ torusDiagonal := by
  change Circle.exp _ * Circle.exp _ = 1
  rw [← Circle.exp_add, ← mul_add, h, mul_one, Circle.exp_two_pi]

/-- A point of the ideal triangle near the vertex `k` and at equal distances from the other two. -/
theorem exists_idealTriangle (k : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) k ∧
      (x : Fin 3 → ℝ) k + 2 * (x : Fin 3 → ℝ) (k + 1) = 1 ∧
      (x : Fin 3 → ℝ) (k + 2) = (x : Fin 3 → ℝ) (k + 1) := by
  have h0 : 0 < min (ε / 3) (1 / 4) := lt_min (by positivity) (by norm_num)
  have h1 : min (ε / 3) (1 / 4) ≤ ε / 3 := min_le_left _ _
  have h2 : min (ε / 3) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  set δ := min (ε / 3) (1 / 4)
  refine ⟨⟨fun i => if i = k then 1 - 2 * δ else δ, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩, ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> linarith
  · rw [Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  · dsimp only
    split_ifs <;> linarith
  · change 1 - ε < if k = k then 1 - 2 * δ else δ
    rw [if_pos rfl]
    linarith
  · fin_cases k <;> simp
  · fin_cases k <;> simp

/-- The other diagonal runs into the vertex `1` of the first face. -/
theorem exists_mem_torusDiagonal_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) 1 ∧
      IdealTriangulation.puncturedTorus.faceMap 0 x ∈ torusDiagonal := by
  obtain ⟨x, hx, h, -⟩ := exists_idealTriangle 1 hε
  refine ⟨x, hx, faceMap_mem_torusDiagonal 0 x ?_⟩
  rw [(IdealTriangulation.unitSquareMap_zero _).1, (IdealTriangulation.unitSquareMap_zero _).2]
  change (x : Fin 3 → ℝ) 1 + 2 * (x : Fin 3 → ℝ) 2 = 1 at h
  change (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 + (x : Fin 3 → ℝ) 2 = 1
  linear_combination h

/-- The other diagonal runs into the vertex `2` of the second face. -/
theorem exists_mem_torusDiagonal_one {ε : ℝ} (hε : 0 < ε) :
    ∃ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) 2 ∧
      IdealTriangulation.puncturedTorus.faceMap 1 x ∈ torusDiagonal := by
  obtain ⟨x, hx, h, h'⟩ := exists_idealTriangle 2 hε
  refine ⟨x, hx, faceMap_mem_torusDiagonal 1 x ?_⟩
  rw [(IdealTriangulation.unitSquareMap_one _).1, (IdealTriangulation.unitSquareMap_one _).2]
  change (x : Fin 3 → ℝ) 2 + 2 * (x : Fin 3 → ℝ) 0 = 1 at h
  change (x : Fin 3 → ℝ) 1 = (x : Fin 3 → ℝ) 0 at h'
  change (x : Fin 3 → ℝ) 1 + ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2) = 1
  linear_combination h + 2 * h'

/-- The turned triangulation comes from the first one by the exchange of the diagonals. -/
theorem isDiagonalExchange_turnedTorus :
    IdealTriangulation.puncturedTorus.IsDiagonalExchange turnedTorus 0 2 1 0 := by
  refine ⟨by decide, rfl, ?_, fun e he => ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩
  · funext f k
    fin_cases f <;> fin_cases k <;> rfl
  · rw [turnedTorus_edgeSet]
    change e ≠ 2 at he
    fin_cases e
    · rfl
    · rfl
    · exact absurd rfl he
  · intro p _
    obtain ⟨⟨f, x⟩, hx⟩ := Quot.exists_rep (IdealTriangulation.puncturedTorus.toHomeomorph.symm p)
    have hp : IdealTriangulation.puncturedTorus.faceMap f x = p :=
      (Homeomorph.symm_apply_eq _).1 hx.symm |>.symm
    fin_cases f
    · exact Or.inl ⟨x, hp⟩
    · exact Or.inr ⟨x, hp⟩
  · intro ε hε
    rw [turnedTorus_edgeSet]
    exact exists_mem_torusDiagonal_zero hε
  · intro ε hε
    rw [turnedTorus_edgeSet]
    exact exists_mem_torusDiagonal_one hε

/-- The three edges of the torus are pairwise not isotopic. -/
theorem injective_torusArc : Function.Injective torusArc :=
  injective_mk_edgeSet isPuncturedSurface_puncturedTorus IdealTriangulation.puncturedTorus

/-- The classes of the edges of the turned triangulation. -/
theorem torusArc'_eq : torusArc' = fun e => IsotopyClass.mk (turnedTorus.edgeSet e) := by
  rw [turnedTorus_edgeSet]
  funext e
  fin_cases e <;> rfl

/-- The three edges of the turned triangulation are pairwise not isotopic. -/
theorem injective_torusArc' : Function.Injective torusArc' :=
  torusArc'_eq ▸ injective_mk_edgeSet isPuncturedSurface_puncturedTorus turnedTorus

/-- The move along the exchange of the diagonals of the torus. -/
theorem isPtolemyMove_torus (x y : Fin 3 → {r : ℝ // 0 < r}) (h₀ : y 0 = x 0) (h₁ : y 1 = x 1)
    (h₂ : (y 2 : ℝ) = ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) / x 2) :
    IsPtolemyMove (listWeights torusArc x) (listWeights torusArc' y) := by
  refine ⟨Fin 2, Fin 3, IdealTriangulation.puncturedTorus, turnedTorus, 0, 1, 2, 0,
    fun e => x e, fun e => y e, by decide, by convert isDiagonalExchange_turnedTorus, rfl,
    congrArg range torusArc'_eq, weightValue_listWeights injective_torusArc x, fun e => ?_,
    fun e he => ?_, ?_⟩
  · exact (congrArg (weightValue _) (congrFun torusArc'_eq e).symm).trans
      (weightValue_listWeights injective_torusArc' y e)
  · change e ≠ 2 at he
    fin_cases e
    · exact congrArg Subtype.val h₀
    · exact congrArg Subtype.val h₁
    · exact absurd rfl he
  · change (y 2 : ℝ) = ((x 0 : ℝ) * x 0 + x 1 * x 1) / x 2
    rw [h₂, sq, sq]

/-- The twist keeps the meridian, and carries the longitude to the other diagonal and the diagonal
to the longitude. -/
theorem map_torusTwist : IsotopyClass.map torusTwist ∘ torusArc = torusArc' ∘ Equiv.swap 1 2 := by
  funext e
  refine (congrArg IsotopyClass.mk (torusTwist.image_eq_preimage_symm _)).trans ?_
  fin_cases e
  · change IsotopyClass.mk (_ ⁻¹' IdealTriangulation.puncturedTorus.edgeSet 0) =
      IsotopyClass.mk (IdealTriangulation.puncturedTorus.edgeSet 0)
    rw [IdealTriangulation.puncturedTorus_edgeSet_zero]
    rfl
  · change IsotopyClass.mk (_ ⁻¹' IdealTriangulation.puncturedTorus.edgeSet 1) = _
    rw [IdealTriangulation.puncturedTorus_edgeSet_one]
    rfl
  · change IsotopyClass.mk (_ ⁻¹' IdealTriangulation.puncturedTorus.edgeSet 2) =
      IsotopyClass.mk (IdealTriangulation.puncturedTorus.edgeSet 1)
    rw [IdealTriangulation.puncturedTorus_edgeSet_one,
      IdealTriangulation.puncturedTorus_edgeSet_two]
    refine congrArg IsotopyClass.mk (Set.ext fun p => ?_)
    exact mul_eq_right (b := (p : Circle × Circle).2)

/-- **A Dehn twist in Penner's representation**: on the once punctured torus it sends `p, q, r` to
`p, r, (p² + r²) / q`. -/
theorem isPtolemyComposite_torusTwist_iff (x y : Fin 3 → {r : ℝ // 0 < r}) :
    IsPtolemyComposite (mapWeights torusTwist (listWeights torusArc x)) (listWeights torusArc y) ↔
      y 0 = x 0 ∧ y 1 = x 2 ∧ (y 2 : ℝ) = ((x 0 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 1 := by
  have hx : mapWeights torusTwist (listWeights torusArc x) =
      listWeights torusArc' (x ∘ Equiv.swap 1 2) := by
    rw [mapWeights_listWeights injective_torusArc, map_torusTwist,
      ← listWeights_comp_equiv injective_torusArc' _ (Equiv.swap 1 2)]
    exact congrArg (listWeights _) (funext fun e => by simp)
  have key : ∀ y : Fin 3 → {r : ℝ // 0 < r}, y 0 = x 0 → y 1 = x 2 →
      (y 2 : ℝ) = ((x 0 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 1 →
      IsPtolemyComposite (mapWeights torusTwist (listWeights torusArc x))
        (listWeights torusArc y) := fun y h₀ h₁ h₂ => by
    rw [hx]
    refine .single (isPtolemyMove_torus y (x ∘ Equiv.swap 1 2) h₀.symm h₁.symm ?_).symm
    change (x 1 : ℝ) = _
    have h0 := (x 0).2
    have h1 := (x 1).2
    rw [h₂, h₀, h₁]
    field_simp
  refine ⟨fun h => ?_, fun h => key y h.1 h.2.1 h.2.2⟩
  have h0 := (x 0).2
  have h1 := (x 1).2
  let z : Fin 3 → {r : ℝ // 0 < r} :=
    ![x 0, x 2, ⟨((x 0 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 1, by positivity⟩]
  have hT : IsIdealTriangulation (range torusArc) := ⟨_, _, IdealTriangulation.puncturedTorus, rfl⟩
  have hyz := (existsUnique_isPtolemyComposite isPuncturedSurface_puncturedTorus
    (isIdealTriangulation_mapWeights (a := listWeights torusArc x) hT torusTwist) hT).unique h
    (key z rfl rfl rfl)
  rw [listWeights_injective injective_torusArc (congrArg (Sigma.mk _) hyz)]
  exact ⟨rfl, rfl, rfl⟩

/-- Consecutive Fibonacci numbers with odd index. -/
theorem fib_mul_fib (n : ℕ) :
    Nat.fib (2 * n + 1) * Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) ^ 2 + 1 := by
  have h : ∀ k, Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := fun _ => Nat.fib_add_two
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring,
      show 2 * (n + 1) + 3 = 2 * n + 1 + 2 + 2 by ring,
      show 2 * (n + 1) + 5 = 2 * n + 1 + 2 + 2 + 2 by ring]
    rw [show 2 * n + 5 = 2 * n + 1 + 2 + 2 by ring, show 2 * n + 3 = 2 * n + 1 + 2 by ring] at ih
    simp only [h, show ∀ k, k + 2 + 1 = k + 1 + 2 from fun _ => rfl] at ih ⊢
    nlinarith [ih]

/-- The Fibonacci number of index `2 n + 1` as a positive real number. -/
def oddFib (n : ℕ) : {r : ℝ // 0 < r} :=
  ⟨Nat.fib (2 * n + 1), Nat.cast_pos.2 (Nat.fib_pos.2 (Nat.succ_pos _))⟩

/-- Three numbers on the edges of the torus. -/
def torusNumbers (x : Fin 3 → {r : ℝ // 0 < r}) : range torusArc → {r : ℝ // 0 < r} :=
  (listWeights torusArc x).2

/-- **The powers of the Dehn twist in Penner's representation**: from `1, 1, 1` they give the
Fibonacci numbers with odd index. -/
theorem torusTwist_pow {r : Homeomorph.MappingClassGroup puncturedTorus →*
      Equiv.Perm (range torusArc → {r : ℝ // 0 < r})}
    (hr : ∀ (m : puncturedTorus ≃ₜ puncturedTorus) x y,
      IsPtolemyComposite (mapWeights m ⟨range torusArc, x⟩) ⟨range torusArc, y⟩ ↔
        r (Homeomorph.MappingClassGroup.mk m) x = y) (n : ℕ) :
    r (Homeomorph.MappingClassGroup.mk torusTwist ^ (n + 1)) (torusNumbers fun _ => ⟨1, one_pos⟩) =
      torusNumbers ![⟨1, one_pos⟩, oddFib n, oddFib (n + 1)] := by
  have step : ∀ x y : Fin 3 → {r : ℝ // 0 < r}, y 0 = x 0 → y 1 = x 2 →
      (y 2 : ℝ) = ((x 0 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 1 →
      r (Homeomorph.MappingClassGroup.mk torusTwist) (torusNumbers x) = torusNumbers y :=
    fun x y h₀ h₁ h₂ => (hr _ _ _).1 ((isPtolemyComposite_torusTwist_iff x y).2 ⟨h₀, h₁, h₂⟩)
  induction n with
  | zero =>
    rw [pow_one]
    refine step _ _ rfl (Subtype.ext ?_) ?_
    · change ((Nat.fib 1 : ℕ) : ℝ) = 1
      simp
    · change ((Nat.fib 3 : ℕ) : ℝ) = ((1 : ℝ) ^ 2 + 1 ^ 2) / 1
      norm_num [Nat.fib_add_two]
  | succ n ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih]
    refine step _ _ rfl rfl ?_
    change ((Nat.fib (2 * n + 5) : ℕ) : ℝ) = ((1 : ℝ) ^ 2 + (Nat.fib (2 * n + 3) : ℕ) ^ 2) /
      (Nat.fib (2 * n + 1) : ℕ)
    rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.fib_pos.2 (Nat.succ_pos _)).ne')]
    have := fib_mul_fib n
    push_cast [← @Nat.cast_inj ℝ] at this
    linarith

end FurtherTheory.PtolemyRepresentation

end
