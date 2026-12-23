import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.CopyTriangles
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.QuadrupleSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.ModelTriangle

/-!
# The weighted counts of a model

Let the frames of a framed quadruple orient discs and triangles by transport.  If, arbitrarily
near the complex structure, the three upper pairs and their triangles have weights that cancel
the tops, and the transported signs sum to zero over the classes of plumbed families, then with
regions at the copies a model has weighted counts: generic paths of the first family and one
generic family at each of its triples serve.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.HasTopCounts`: cancelling weights at the upper
  families.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.HasPlumbedSums`: class sums of the transported
  signs.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasModelCounts_of_topCounts`: the counts.
-/

open scoped Manifold ContDiff ENNReal Topology

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

open FloerAnalysis.Orientation (IsSignSystem)

open FloerTheory.SignedRectangles

open FarFloer.ContactIndependence (TriangleOrientation)

open FarFloer.Signs (SignFunction IsNormalised IsTriangleSignSystem triangleOrientationSign)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory _root_.FloerTheory.InfinityPrime

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M) [Fact (1 ≤ (3 : ℝ≥0∞))]
  [Fact (1 ≤ (4 : ℝ≥0∞))]
  {F : RectangleSigns.FramedQuadruple (d := M.d) (torus (range ∘ M.curve 0))
    (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3))}
  {s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}
  (sgn : (Fin M.d → ℝ) → (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d)
  (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)

/-- Arbitrarily near the complex structure there are good paths of the three upper pairs at which
some regular family and some weights by points off the curves make the tops cycles of the
transported signs with product zero. -/
def HasTopCounts (θ : M.Generator 1 2) (θ' : M.Generator 2 3) (m : Fin M.k) (q : ℕ) : Prop :=
  ∀ U ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
    ∃ J : Fin 4 → Fin 4 → M.PathOn,
      (∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b)) ∧
      (J 1 2 ∈ U ∧ J 2 3 ∈ U ∧ J 1 3 ∈ U) ∧
      (Δ.IsGoodPath 4 1 2 (by decide) (J 1 2) ∧ Δ.IsGoodPath 4 2 3 (by decide) (J 2 3) ∧
        Δ.IsGoodPath 4 1 3 (by decide) (J 1 3)) ∧
      (Δ.IsRegularPath 3 1 2 (by decide) (J 1 2) ∧ Δ.IsRegularPath 3 2 3 (by decide) (J 2 3) ∧
        Δ.IsRegularPath 3 1 3 (by decide) (J 1 3)) ∧
      ∀ o123 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.1)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.1) (pathSystem Δ hs hins (by decide) hF.2.2)
          (J 1 2) (J 2 3) (J 1 3) (tamedFamilies M 1 2 3) ∅,
        (∀ x y v ψ K r b, o123.sign (x := x) (y := y) (v := v) ψ K r b =
          triangleOrientationSign sgn F.bcd x.1 y.1 v.1 K r b) →
        ∃ (L₃ : M.FamilyOn) (ι : Type) (_ : Fintype ι) (u : ι → (ZMod q)ˣ) (P Q : ι → M.Surface),
          Δ.IsRegularFamily 4 J 1 2 3 L₃ ∧
          ((∀ b a k, P b ∉ range (M.curve a k)) ∧ ∀ b a k, Q b ∉ range (M.curve a k)) ∧
          (∀ y k, weightedDiscs u P Q (pathSystem Δ hs hins (by decide) hF.1.2.1) (J 1 2) (M.w m)
            θ y k = 0) ∧
          (∀ y k, weightedDiscs u P Q (pathSystem Δ hs hins (by decide) hF.2.1.2.1) (J 2 3) (M.w m)
            θ' y k = 0) ∧
          ∀ y k, weightedTriangles u P Q o123 L₃ (M.w m) θ θ' y k = 0

/-- At good paths and regular families of the quadruple, each truncation has a regular plumbed
family over whose classes at the middle corners `θ`, `θ'` the transported signs sum to zero, with
units at the first corners of the lower pairs of triangles. -/
def HasPlumbedSums (θ : M.Generator 1 2) (θ' : M.Generator 2 3) (m : Fin M.k) : Prop :=
  ∀ (J : Fin 4 → Fin 4 → M.PathOn),
    (∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b)) →
    (∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b)) →
    ∀ L₁ L₂ L₃ L₄ : M.FamilyOn, Δ.IsRegularFamily 4 J 0 1 2 L₁ →
    Δ.IsRegularFamily 4 J 0 2 3 L₂ → Δ.IsRegularFamily 4 J 1 2 3 L₃ →
    Δ.IsRegularFamily 4 J 0 1 3 L₄ →
    ∀ (o012 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.1)
          (pathSystem Δ hs hins (by decide) hF.1.2.1) (pathSystem Δ hs hins (by decide) hF.1.2.2)
          (J 0 1) (J 1 2) (J 0 2) (tamedFamilies M 0 1 2) ∅)
      (o023 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.2)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.1)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.2)
          (J 0 2) (J 2 3) (J 0 3) (tamedFamilies M 0 2 3) ∅)
      (o123 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.1)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.1) (pathSystem Δ hs hins (by decide) hF.2.2)
          (J 1 2) (J 2 3) (J 1 3) (tamedFamilies M 1 2 3) ∅)
      (o013 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.1)
          (pathSystem Δ hs hins (by decide) hF.2.2) (pathSystem Δ hs hins (by decide) hF.2.1.2.2)
          (J 0 1) (J 1 3) (J 0 3) (tamedFamilies M 0 1 3) ∅),
      (∀ x y v ψ K r b, o012.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.abc x.1 y.1 v.1 K r b) →
      (∀ x y v ψ K r b, o023.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.acd x.1 y.1 v.1 K r b) →
      (∀ x y v ψ K r b, o123.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.bcd x.1 y.1 v.1 K r b) →
      (∀ x y v ψ K r b, o013.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.abd x.1 y.1 v.1 K r b) →
      ∀ β : ℕ, ∃ (σ : ℝ → ℝ) (T a b : ℝ) (Jr : _) (r : _) (κ : M.Generator 0 1 → ℤ)
        (κ' : M.Generator 0 1 → M.Generator 1 2 → ℤ) (μ : M.Generator 0 1 → ℤ),
        (∀ x, IsUnit (μ x)) ∧ IsRegularPlumbing Δ 4 0 1 2 3 J L₁ L₂ L₃ L₄ β σ T a b Jr ∧
        ∀ x v, HasClassSumsAt J L₁ L₂ L₃ L₄ Jr m β
          (fun x y t => (pathSystem Δ hs hins (by decide) hF.1.1).diskSign (x := x) (y := y)
            (J 0 1) t.1.1 t.2.1)
          (fun x y t => (pathSystem Δ hs hins (by decide) hF.1.2.1).diskSign (x := x) (y := y)
            (J 1 2) t.1.1 t.2.1)
          (fun x y t => (pathSystem Δ hs hins (by decide) hF.2.1.2.1).diskSign (x := x) (y := y)
            (J 2 3) t.1.1 t.2.1)
          (fun x y t => (pathSystem Δ hs hins (by decide) hF.2.1.2.2).diskSign (x := x) (y := y)
            (J 0 3) t.1.1 t.2.1)
          (fun x y v t => o012.triangleSign (x := x) (y := y) (v := v) L₁ t.1.1 t.2.1)
          (fun x y v t => o023.triangleSign (x := x) (y := y) (v := v) L₂ t.1.1 t.2.1)
          (fun x y v t => o123.triangleSign (x := x) (y := y) (v := v) L₃ t.1.1 t.2.1)
          (fun x y v t => o013.triangleSign (x := x) (y := y) (v := v) L₄ t.1.1 t.2.1)
          r κ κ' μ x θ θ' v

variable {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2} {m : Fin M.k} {q : ℕ}

/-- **The weighted counts of a model** from cancelling weights at the upper families, the class
sums of the transported signs and regions at the copies. -/
theorem hasModelCounts_of_topCounts (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hsgn : IsTriangleSignSystem s sgn) (htop : HasTopCounts Δ sgn hF hs hins θ θ' m q)
    (hsums : HasPlumbedSums Δ sgn hF hs hins θ θ' m)
    (hfirst : ∀ x, HasCopyRegions x θ (g (Sum.inl x)))
    (hsecond : ∀ y, HasCopyRegions (g (Sum.inr y)) θ' y) :
    HasModelCounts Δ θ θ' g m q := by
  classical
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have : Finite (M.Generator 0 1) := (M.pair 0 1 h01.ne).finite_generator
  have : Finite (M.Generator 0 3) := (M.pair 0 3 h03.ne).finite_generator
  refine ⟨Unit, inferInstance, fun _ => pathSystem Δ hs hins h01.ne hF.1.1,
    fun _ => pathSystem Δ hs hins h02.ne hF.1.2.2, fun _ => pathSystem Δ hs hins h03.ne hF.2.1.2.2,
    fun U hU R₁ R₂ R₃ hR₁ hR₂ hR₃ => ?_⟩
  obtain ⟨O₁, hO₁, hcard₁⟩ := exists_nhds_forall_card_copy Δ h01.ne h12.ne h02.ne hp hp' hadm hk m
    id θ (fun x => g (Sum.inl x)) hfirst
  obtain ⟨O₂, hO₂, hcard₂⟩ := exists_nhds_forall_card_copy Δ h02.ne h23.ne h03.ne hp hp' hadm hk m
    (fun y => g (Sum.inr y)) θ' id hsecond
  -- the six paths
  set O := U ∩ (O₁ ∩ O₂)
  have hO : O ∈ 𝓝 _ := Filter.inter_mem hU (Filter.inter_mem hO₁ hO₂)
  obtain ⟨J', hJ', ⟨u12, u23, u13⟩, ⟨g12, g23, g13⟩, ⟨s12, s23, s13⟩, hJ'top⟩ := htop O hO
  have hpath : ∀ (b : Fin 4) (hb : (0 : Fin 4) < b) (R : M.PathOn → Prop),
      (Δ.pairData 0 b hb.ne).HoldsForGenericPath R →
      ∃ P ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P ∧
        R P ∧ Δ.IsGoodPath 4 0 b hb.ne P ∧ Δ.IsRegularPath 3 0 b hb.ne P := by
    intro b hb R hR
    have hboth := (Δ.pairData 0 b hb.ne).holdsForGenericPath_forall (ι := Fin 3)
      (P := ![R, Δ.IsGoodPath 4 0 b hb.ne, Δ.IsRegularPath 3 0 b hb.ne]) fun k => by
      fin_cases k
      exacts [hR, Δ.holdsForGenericPath_isGoodPath hp hp' hb.ne (hadm.pair hb.ne),
        Δ.holdsForGenericPath_isRegularPath (by norm_num) (by norm_num) hb.ne]
    obtain ⟨P, hPO, -, hP⟩ :=
      (Δ.pairData 0 b hb.ne).toNearlySymmetricData.exists_generic_near_complexStructure hboth hO
    exact ⟨P, hPO, (hP 1).path, hP 0, hP 1, hP 2⟩
  obtain ⟨P₁, u01, n01, r₁, g01, s01⟩ := hpath 1 h01 R₁ hR₁
  obtain ⟨P₂, u02, n02, r₂, g02, s02⟩ := hpath 2 h02 R₂ hR₂
  obtain ⟨P₃, u03, n03, r₃, g03, s03⟩ := hpath 3 h03 R₃ hR₃
  set J : Fin 4 → Fin 4 → M.PathOn := fun a b => if a = 0 then ![J' 0 0, P₁, P₂, P₃] b else J' a b
  have hJ : ∀ a b,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b) :=
    fun a b => by fin_cases a <;> fin_cases b <;> first | exact hJ' _ _ | assumption
  have hgood : ∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b) := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | assumption | exact absurd h (by decide)
  have hreg : ∀ a b (h : a < b), Δ.IsRegularPath 3 a b h.ne (J a b) := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | assumption | exact absurd h (by decide)
  -- the systems
  obtain ⟨o012, o023, o123, o013, e012, e023, e123, e013⟩ :=
    exists_quadrupleSystems Δ hF hs hins hsgn (J := J) fun a b h => (hgood a b h).path
  -- the families
  have hgen : ∀ {a b c : Fin 4} (hab : a < b) (hbc : b < c) (hac : a < c),
      HoldsForGenericTriangleFamily (range ∘ M.curve a) (range ∘ M.curve b) (range ∘ M.curve c)
        Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c) (J a c) (Δ.IsRegularFamily 4 J a b c) :=
    fun {a b c} hab hbc hac T hT => by
      obtain ⟨hex, V, hV, hd, hVP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hab.ne
        hbc.ne hac.ne (hgood a b hab).path (hgood b c hbc).path (hgood a c hac).path hp hp'
        (fun T _ => Δ.hasTriangleCoefficients hab.ne hbc.ne _ _ _ T)
        (fun T _ => Δ.hasTriangleFredholm hab.ne hbc.ne hac.ne (hgood a b hab).path
          (hgood b c hbc).path (hgood a c hac).path hp hp' T) T hT
      exact ⟨hex, V, hV, hd, fun L hL => ⟨hVP L hL, T, hT, L.2⟩⟩
  obtain ⟨L₁, hL₁, hone₁⟩ := hcard₁ _ u01.2.1 _ u12.2.1 _ u02.2.1 g01.path g12.path g02.path _
    (hgen h01 h12 h02)
  obtain ⟨L₂, hL₂, hone₂⟩ := hcard₂ _ u02.2.2 _ u23.2.2 _ u03.2.2 g02.path g23.path g03.path _
    (hgen h02 h23 h03)
  obtain ⟨L₄, hL₄⟩ : ∃ L, Δ.IsRegularFamily 4 J 0 1 3 L := by
    obtain ⟨⟨K₀, hK₀⟩, V, -, hd, hVP⟩ := hgen h01 h13 h03 1 le_rfl
    obtain ⟨L, hL⟩ := @Dense.nonempty _ _ _ ⟨⟨K₀, hK₀⟩⟩ hd
    exact ⟨L.1, hVP L hL⟩
  obtain ⟨L₃, ι, hι, u, P, Q, hL₃, hPQ, hθ, hθ', hprod⟩ := hJ'top o123 e123
  have hsums' := hsums J hJ hgood L₁ L₂ L₃ L₄ hL₁ hL₂ hL₃ hL₄ o012 o023 o123 o013 e012 e023 e123
    e013
  exact ⟨(), J, ⟨u01.1, u02.1, u03.1⟩, ⟨r₁, r₂, r₃⟩, hJ, fun a b h => ⟨hgood a b h, hreg a b h⟩,
    L₁, L₂, L₃, L₄, _, _, _, _, _, _, _,
    _, _, _, _, o012, o023, o123, o013, ι, hι, u, P, Q, ⟨hL₁, hL₂, hL₃, hL₄⟩,
    ⟨mem_tamedFamilies Δ hL₁, mem_tamedFamilies Δ hL₂, mem_tamedFamilies Δ hL₃,
      mem_tamedFamilies Δ hL₄⟩, hPQ, hθ, hθ', hprod, hone₁, hone₂,
    fun β => let ⟨σ, T, a, b, Jr, r, κ, κ', μ, _, hPl, hsum⟩ := hsums' β
      ⟨σ, T, a, b, Jr, r, κ, κ', μ, hPl, hsum⟩⟩

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
