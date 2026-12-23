/-
The value of a class function on a crossing change between two curves of a surface.
-/
import Canon.Lemmas.Goldman.Diagram.Switch.Relation
import Canon.Lemmas.Goldman.Diagram.SmoothingValue
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# The value of a crossing change

Let two curves `γ 0`, `γ 1` of a surface `F` cross at `p = γ 0 t₁ = γ 1 t₂`, with loops `α` and
`β` at `p`.  A function `Ψ` of framed links which is the product of the values `-G` on the
shadows of the components, for a class function `G` invariant under inversion, takes on the
difference of the two smoothings of the crossing the value `-σ (G (α β) - G (α β⁻¹))`, where `σ`
is the sign of the crossing.

## Main definitions and results

* `Goldman.IsDiagram.curveLoop`: the loop of a curve at one of its points.
* `Goldman.IsDiagram.pairValue`: the value `G (α β) - G (α β⁻¹)`.
* `Goldman.IsCrossingChart.exists_switch_value`: the value of a crossing change.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
  [PathConnectedSpace Y] {R : Type*}

/-- The value of a pulled back class function on a closed path is the value of the function on
the image of the path. -/
theorem loopValue_comp_map (f : C(X, Y)) {x : X} {G : FundamentalGroup Y (f x) → R}
    (hconj : ∀ a g, G (a * g * a⁻¹) = G g) {y : X} (a : Path.Homotopic.Quotient y y) :
    loopValue (fun g => G (FundamentalGroup.map f x g)) a = loopValue G (a.map f) := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  rw [loopValue_eq hconj ((PathConnectedSpace.somePath y x).map f.continuous)]
  unfold loopValue
  refine congrArg G ?_
  rw [fundamentalGroupMulEquivOfPath_apply, fundamentalGroupMulEquivOfPath_apply]
  show FundamentalGroup.map f x (fromPath (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath y x).symm.trans (a.trans (PathConnectedSpace.somePath y x))))) =
    fromPath (Path.Homotopic.Quotient.mk
      (((PathConnectedSpace.somePath y x).map f.continuous).symm.trans
        ((a.map f.continuous).trans ((PathConnectedSpace.somePath y x).map f.continuous))))
  rw [← Path.map_trans, Path.map_symm, ← Path.map_trans]
  rfl

end FundamentalGroup

namespace Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a concatenation of classes of paths is the concatenation of the images. -/
theorem map_trans_eq (f : C(X, Y)) {x y z : X} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) : (a.trans b).map f = (a.map f).trans (b.map f) := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  rw [← mk_trans, ← mk_map, ← mk_map, ← mk_map, Path.map_trans, mk_trans]

/-- The image of a reversed class of paths is the reversed image. -/
theorem map_symm_eq (f : C(X, Y)) {x y : X} (a : Path.Homotopic.Quotient x y) :
    a.symm.map f = (a.map f).symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  rfl

end Path.Homotopic.Quotient

namespace Goldman

open FundamentalGroup Path.Homotopic.Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {γ : Fin n → ℝ → F}

/-- A curve of a diagram as a continuous map of the line. -/
def IsDiagram.curve (h : IsDiagram J γ) (i : Fin n) : C(ℝ, F) :=
  ⟨γ i, (h.contMDiff i).continuous⟩

/-- The class of the loop of the `i`-th curve at its point `P = γ i t`. -/
def IsDiagram.curveLoop (h : IsDiagram J γ) (i : Fin n) (t : ℝ) {P : F} (hP : γ i t = P) :
    Path.Homotopic.Quotient P P :=
  track (h.curve i) t (t + 1) hP ((h.periodic i t).trans hP)

/-- The value `G (α β) - G (α β⁻¹)` at the crossing `γ i t = γ j t'` with the loops `α`, `β`. -/
def IsDiagram.pairValue [PathConnectedSpace F] (h : IsDiagram J γ) {x : F} {S : Type*} [Sub S]
    (G : FundamentalGroup F x → S) {i j : Fin n} {t t' : ℝ} (heq : γ i t = γ j t') : S :=
  loopValue G ((h.curveLoop i t rfl).trans (h.curveLoop j t' heq.symm)) -
    loopValue G ((h.curveLoop i t rfl).trans (h.curveLoop j t' heq.symm).symm)

variable [IsManifold J ∞ F] [T2Space F] [FiniteDimensional ℝ E] {o : Manifold.Orientation J F}
  {i₁ i₂ : Fin n} {t₁ t₂ σ a : ℝ} {Γ : EuclideanSpace ℝ (Fin 2) → F}

/-- **The value of a crossing change between two curves.**  In the situation of a crossing change
of a diagram of two curves there are framed links `L₀`, `L∞` with
`[L] - [L'] = (A - A⁻¹) ([L₀] - [L∞])` in every skein module, and every function of framed links
given by the products of the values `-G` on the shadows of their components takes on them values
with the difference `-σ (G (α β) - G (α β⁻¹))`. -/
theorem IsCrossingChart.exists_switch_value [PathConnectedSpace F]
    (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ) (hi : i₁ ≠ i₂)
    (hall : ∀ j, j = i₁ ∨ j = i₂) (heq : γ i₁ t₁ = γ i₂ t₂) {g g' : Fin n → ℝ → ℝ}
    (hg : IsHeights γ g) (hg' : IsHeights γ g') (hgt : g i₂ t₂ < g i₁ t₁)
    (hlt : g' i₁ t₁ < g' i₂ t₂)
    (hsame : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → ¬ SameParam i₁ t₁ i t →
      ¬ SameParam i₂ t₂ i t → g i t < g j t' → g' i t < g' j t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r')
    {L L' : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = Skein.bandSet (liftBands γ g r))
    (hL' : (L' : Set (F × ℝ)) = Skein.bandSet (liftBands γ g' r'))
    {x : F} {S : Type*} [CommRing S] {G : FundamentalGroup F x → S}
    (hconj : ∀ a g, G (a * g * a⁻¹) = G g) (hinv : ∀ g, G g⁻¹ = G g)
    (Ψ : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) → S)
    (hΨ : ∀ (k : ℕ) (L : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (c : Fin k → C(Circle, F × ℝ)), L.HasCores c → ∀ δ : Fin k → FundamentalGroup F x,
      (∀ i, RepresentsLoop (δ i) (ContinuousMap.fst.comp (c i))) → Ψ L = ∏ i, -G (δ i)) :
    ∃ L₀ Li : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (∀ (R : Type*) [CommRing R] (A : Rˣ),
        Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L -
            Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L' =
          ((A : R) - ((A⁻¹ : Rˣ) : R)) • (Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L₀ -
            Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A Li)) ∧
      Ψ L₀ - Ψ Li = (if 0 < σ then (-1 : S) else 1) * h.pairValue G heq := by
  obtain ⟨Lp, Lm, L₀, Li, κ, φ, d, n₀, c₀, n₁, c₁, hp, hm, h₁, h₂, hst, hκ, hφ, hd, -, hc₀, hc₁,
    hV₀, hV₁⟩ := hΓ.exists_switch h hg hg' hgt hlt hsame hr hr' hL hL'
  refine ⟨L₀, Li, fun R _ A => IsCrossingChart.mk_sub_mk_of_switch A hp hm h₁ h₂, ?_⟩
  have : PathConnectedSpace (F × ℝ) := inferInstance
  set π : C(F × ℝ, F) := ContinuousMap.fst with hπ
  let x' : F × ℝ := (x, 0)
  let G' : FundamentalGroup (F × ℝ) x' → S := fun g => G (FundamentalGroup.map π x' g)
  have hconj' : ∀ b g, G' (b * g * b⁻¹) = G' g := fun b g => by
    show G (FundamentalGroup.map π x' (b * g * b⁻¹)) = G (FundamentalGroup.map π x' g)
    rw [map_mul, map_mul, map_inv]
    exact hconj _ _
  have hinv' : ∀ g, G' g⁻¹ = G' g := fun g => by
    show G (FundamentalGroup.map π x' g⁻¹) = G (FundamentalGroup.map π x' g)
    rw [map_inv]
    exact hinv _
  choose δ hδ using fun j => exists_representsLoop x' (d j)
  choose α hα using fun j => exists_representsLoop x' (c₀ j)
  choose β hβ using fun j => exists_representsLoop x' (c₁ j)
  rw [hΨ n₀ L₀ c₀ hc₀ (fun i => FundamentalGroup.map π x' (α i)) fun i => (hα i).map π,
    hΨ n₁ Li c₁ hc₁ (fun i => FundamentalGroup.map π x' (β i)) fun i => (hβ i).map π]
  have key := hst.prod_smoothing_sub (F := G') hi hΓ.pos hconj' hinv' hd hδ
    (fun i => hc₀.injective i) (fun i j hij => hc₀.disjoint_range hij) hV₀ hα
    (fun i => hc₁.injective i) (fun i j hij => hc₁.disjoint_range hij) hV₁ hβ
  refine key.trans ?_
  have : IsEmpty {j : Fin n // j ≠ i₁ ∧ j ≠ i₂} :=
    ⟨fun j => (hall j.1).elim j.2.1 j.2.2⟩
  rw [Fintype.prod_empty, mul_one]
  have hsgn : (0 < σ * a) = (0 < σ) := propext (mul_pos_iff_of_pos_right hΓ.pos)
  simp only [hsgn]
  congr 1
  -- the loops at the crossing, pushed down to the surface
  have hP : π (κ i₁ t₁) = γ i₁ t₁ := hκ i₁ t₁
  have htr : ∀ (i : Fin n) (t : ℝ) (P : F × ℝ) (hP : κ i t = P) (hP' : κ i (t + 1) = P)
      (hQ : γ i t = π P),
      (track (κ i) t (t + 1) hP hP').map π = h.curveLoop i t hQ := by
    intro i t P hP hP' hQ
    subst hP
    rw [← mk_push (κ i) rfl hP' (PathConnectedSpace.somePath t (t + 1)), ← mk_map]
    exact (track_eq_mk (h.curve i) hQ _ (PathConnectedSpace.somePath t (t + 1)) _
      fun s => hκ i _).symm
  have hτ : ∀ {a b : EuclideanSpace ℝ (Fin 3)} {P Q : F × ℝ} (ha : φ a = P) (hb : φ b = Q)
      (_ : a 0 = b 0) (_ : a 1 = b 1) (hPQ : π P = π Q),
      (track φ a b ha hb).map π = (Path.Homotopic.Quotient.refl (π P)).cast rfl hPQ.symm := by
    intro a b P Q ha hb h0 h1 hPQ
    subst ha hb
    rw [← mk_push φ rfl rfl (Path.segment a b), ← mk_map]
    change Path.Homotopic.Quotient.mk _ =
      Path.Homotopic.Quotient.mk ((Path.refl (π (φ a))).cast rfl hPQ.symm)
    congr 1
    ext s
    show (φ (Path.segment a b s)).1 = (φ a).1
    rw [hφ]
    simp only [crossingBall, Path.segment_apply, AffineMap.lineMap_apply_module]
    congr 1
    ext k
    fin_cases k
    · simp [← h0]; ring
    · simp [← h1]; ring
  rw [loopValue_comp_map π (x := x') (G := G) hconj, loopValue_comp_map π (x := x') (G := G) hconj,
    IsDiagram.pairValue]
  have hA : hst.overLoop.map π = h.curveLoop i₁ t₁ hP.symm :=
    htr i₁ t₁ _ rfl (hst.periodic i₁ t₁) hP.symm
  have hφ0 : ∀ z : EuclideanSpace ℝ (Fin 3), z 0 = 0 → z 1 = 0 → π (φ z) = γ i₁ t₁ := by
    intro z h0 h1
    show (φ z).1 = γ i₁ t₁
    rw [hφ]
    have := hΓ.axis_fst 0 (by norm_num)
    rw [mul_zero, add_zero] at this
    rw [this]
    simp [crossingBall, h0, h1]
  have hU : π (φ (Skein.Homotopy.underCore 0)) = γ i₁ t₁ :=
    hφ0 _ (by simp [Skein.Homotopy.underCore]) (by simp [Skein.Homotopy.underCore])
  have hB : hst.underLoop.map π =
      (h.curveLoop i₂ t₂ heq.symm).cast hP hP := by
    have hQ : γ i₂ t₂ = π (φ (Skein.Homotopy.underCore 0)) := (hU.trans heq).symm
    simp only [Skein.Homotopy.IsCrossingCores.underLoop, map_trans_eq]
    rw [htr i₂ t₂ (φ (Skein.Homotopy.underCore 0)) _ _ hQ,
      hτ _ _ (by simp [Skein.Homotopy.overCore, Skein.Homotopy.underCore])
        (by simp [Skein.Homotopy.overCore, Skein.Homotopy.underCore]) (hP.trans hU.symm),
      hτ _ _ (by simp [Skein.Homotopy.overCore, Skein.Homotopy.underCore])
        (by simp [Skein.Homotopy.overCore, Skein.Homotopy.underCore]) (hU.trans hP.symm)]
    clear hA
    generalize π (φ (Skein.Homotopy.underCore 0)) = U at hU hQ
    generalize π (κ i₁ t₁) = V at hP
    subst hP
    subst hU
    simp
  rw [map_trans_eq, map_trans_eq, map_symm_eq, hA, hB]
  clear hA hB
  generalize π (κ i₁ t₁) = V at hP
  subst hP
  simp
  rfl

end Goldman
