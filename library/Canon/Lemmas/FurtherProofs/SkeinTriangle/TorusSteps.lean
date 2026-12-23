/-
The maps of three changes of a crossing are invertible in the example.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CompactParts
import Canon.Lemmas.FurtherProofs.SkeinTriangle.StepPassage
import Canon.Lemmas.FurtherProofs.SkeinTriangle.StepPath

/-!
# Three changes between slices of the example

The quotient of the flat three-torus is a product of a circle and a sphere with four fibres.  Three
changes of one crossing bring it back to itself.  In the part between slices before and after the
changes there is a path of metrics whose solutions of low energy are known.  So the sweeps to a wall
round the last two changes are invertible if they begin at walls before the last change.

## Main results

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_isLowestPath`: the path.
* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_hasUnitSweeps`: the sweeps.
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace Bordism

/-- A shortcut for the products in the statements. -/
local instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × CircleSphere) := inferInstance

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {κ : Type}
  {U : κ → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : κ → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4} {F : QuaternionBundle T}
  {r : ℝ}

/-- **Paths in the part between two slices** `K` and `K'` before and after the three changes.  The
map `e` to the product of the line, a circle and a sphere only changes the points of the ends. -/
theorem IsTripleStep.exists_isLowestPath (hG : IsTripleStep Q B S τ G j) (hQ : IsAngular h U f Q)
    (hB : IsTorusBall B) (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hS : S.IsOriented torusOrientation) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    (hT : (R.remodel c₀).IsPositive T (.refl _))
    {V₀ : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV₀ : ∀ x p q, V₀ x (p * q) = V₀ x p * V₀ x q)
    (hF : (G.remodel c₀).IsCovered F.toMetricBundle (.refl _) V₀)
    {K K' : Wall F torusFloer.datum r} (hr : 0 ≤ r) {a a' s : ℝ} (hs : 0 < s)
    (ha : a + s * (r + 4) < τ 2) (ha' : τ 0 + 1 < a' - s * (r + 4))
    (hK : ∀ p : ℝ × CircleSphere, K.map p = (a + s * p.1, p.2))
    (hKp : ∀ x : Remodel c₀ (ConeManifold D), K.place x = (x.1 - a) / s)
    (hK' : ∀ p : ℝ × CircleSphere, K'.map p = (a' + s * p.1, p.2))
    (hKp' : ∀ x : Remodel c₀ (ConeManifold D), K'.place x = (x.1 - a') / s)
    (hV : ∀ x, x ∈ K.core ∨ x ∈ K'.core → V₀ x = .refl ℝ ℍ[ℝ]) (X : Passage K K') :
    ∃ e : X.part → ℝ × CircleSphere, Continuous e ∧
      (∀ x, X.ends.time x ≤ 0 → e x = (x : Remodel c₀ (ConeManifold D))) ∧
      (∀ x, 0 < X.ends.time x → (e x).1 ∉ Icc (τ 2) (τ 0 + 1)) ∧
      ∀ {C Z : Fin 2 → Set X.part}, (∀ i, IsCompact (C i)) → (∀ i, IsCompact (Z i)) →
        (∀ x ∈ C 0, (e x).2 ∈ B '' closedBall 0 1 → (e x).1 ∉ Icc (τ 1) (τ 0 + 1)) →
        (∀ x ∈ C 1, (e x).2 ∈ B '' closedBall 0 1 → (e x).1 ∉ Icc (τ 2) (τ 1 + 1)) →
        (∀ x ∈ Z 0, (e x).2 ∈ B '' closedBall 0 1 → τ 2 + 1 / 2 < (e x).1) →
        (∀ x ∈ Z 1, (e x).2 ∈ B '' closedBall 0 1 → (e x).1 < τ 0 + 1 / 2) →
        ∃ b, ∀ c, ∃ δ > 0, ∃ s P,
          X.ends.IsLowestPath X.late P s C Z b c δ (Real.pi ^ 2 / 4) := by
  have h5 := hG.exists_latitudePath hQ hB hBQ hS h₁ h₀
  obtain ⟨b₀, hb₀⟩ := h5
  have h6 := hG.exists_isEquivalence hT hV₀ hF hr hs ha ha' hK hKp hK' hKp' hV X
    (b := max b₀ (max (|a| + s * (r + 4)) (|a'| + s * (r + 4))))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨e, V, C₀, he, hC₀, he0, hel, her, het⟩ := h6
  refine ⟨e, he.continuous, he0, het, fun {C Z} hC hZ h1 h2 h3 h4 => ?_⟩
  exact hb₀ he X.isLateTerm (fun A hA x => norm_le_zero_iff.1 (X.norm_late_le le_rfl
    (Sum.rec (fun _ _ _ _ => norm_zero.le) fun _ _ _ _ => norm_zero.le) A hA x)) hC₀ _
    (le_max_left _ _) hel her hC hZ h1 h2 h3 h4

/-- **The three changes are invertible in the example.**  The wall `v` between the last two changes
has no critical connections.  The metric of a wall round the last two changes is given.  If the term
of its slice is small and all indices inside of it are odd, then there are data inside of it to
which all sweeps are invertible that begin before `v`. -/
theorem IsTripleStep.exists_hasUnitSweeps (hG : IsTripleStep Q B S τ G j) (hQ : IsAngular h U f Q)
    (hB : IsTorusBall B) (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hS : S.IsOriented torusOrientation) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    -- an isomorphic bundle
    (hT : (R.remodel c₀).IsPositive T (.refl _))
    {V₀ : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV₀ : ∀ x p q, V₀ x (p * q) = V₀ x p * V₀ x q)
    (hF : (G.remodel c₀).IsCovered F.toMetricBundle (.refl _) V₀)
    -- the slices before and after the changes
    {K K' : Wall F torusFloer.datum r} {a a' s : ℝ} (hs : 0 < s) (ha : a + s * (r + 4) < τ 2)
    (ha' : τ 0 + 1 < a' - s * (r + 4)) (hK : ∀ p : ℝ × CircleSphere, K.map p = (a + s * p.1, p.2))
    (hKp : ∀ x : Remodel c₀ (ConeManifold D), K.place x = (x.1 - a) / s)
    (hKτ : ∀ x : Remodel c₀ (ConeManifold D), x ∈ K.core → x.1 < τ 2)
    (hK' : ∀ p : ℝ × CircleSphere, K'.map p = (a' + s * p.1, p.2))
    (hKp' : ∀ x : Remodel c₀ (ConeManifold D), K'.place x = (x.1 - a') / s)
    (hKτ' : ∀ x : Remodel c₀ (ConeManifold D), x ∈ K'.core → τ 0 + 1 < x.1)
    (hV : ∀ x, x ∈ K.core ∨ x ∈ K'.core → V₀ x = .refl ℝ ℍ[ℝ]) (X : Passage K K')
    -- the wall without critical connections
    {L : SliceDatum (𝓡 3)} [IsEmpty L.CriticalClass] [ConnectedSpace L.Slice] (hL : L.term = 0)
    {v : Wall F L r} (hKv : K.AreApart v 1 1) (hvK' : v.AreApart K' 1 1)
    (hv : ∀ x : Remodel c₀ (ConeManifold D), x ∈ v.core → x.2 ∈ B '' closedBall 0 1 →
      x.1 ∈ Ioo (τ 1 + 1) (τ 0))
    -- the metric of the wall round the last two changes
    {g : T.Stretch} {C : Set (Remodel c₀ (ConeManifold D))}
    (hC : ∀ x ∈ C, x.2 ∈ B '' closedBall 0 1 → τ 2 + 1 / 2 < x.1 ∧ x.1 ∉ Icc (τ 1) (τ 0 + 1))
    {Z : InstantonKnot.Slab r} {c : ℝ} (hc : 11 ≤ c) (hr : c + 9 ≤ r) (hZ : c + 7 ≤ Z.lower)
    (hZ' : Z.upper + (c + 7) ≤ 2 * r) :
    ∃ η > 0, ∀ {H' : FloerSlice} {J' : Wall F H'.datum r}, J'.metric = g → J'.core = C →
      H'.datum.term.bound ≤ η → ∀ {I' : WallPart (fun _ : Unit => J') fun _ => 1}
        {O' : Passage.Outside J' K K'} (n' : X.WallNeck I' O'),
        (∀ V' : Family I'.bundle Unit, I'.IsComplete V' 4 → V'.HasDimensionsAlong I'.ends ⊤ 1) →
          ∃ V', I'.IsComplete V' 4 ∧ Passage.HasUnitSweeps n' v Z c V' := by
  have hr0 : 0 ≤ r := by linarith
  by_cases hJ : IsCompact C ∧ (∀ x ∈ C, r + 4 ≤ K.place x) ∧ ∀ x ∈ C, K'.place x ≤ -(r + 4)
  swap
  · refine ⟨1, one_pos, fun {H' J'} _ h1 _ {I' O'} n' _ => (hJ ?_).elim⟩
    subst h1
    refine ⟨J'.isCompact_core, fun x hx => ?_, fun x hx => ?_⟩
    · have h2 : -1 * K.place x ≤ -(r + 4) := (n'.areApart_right (.inl ())).place_le_of_mem_core hx
      linarith
    · have h2 : 1 * K'.place x ≤ -(r + 4) := (n'.areApart_right (.inr ())).place_le_of_mem_core hx
      linarith
  have h1 := hG.exists_isLowestPath hQ hB hBQ hS h₁ h₀ hT hV₀ hF hr0 hs ha ha' hK hKp hK' hKp' hV X
  obtain ⟨e, he, he0, het, hP⟩ := h1
  have hBc : IsClosed (B '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hB.isOrientedBall.1.continuous).isClosed
  have hU (l u : ℝ) : IsOpen {x | (e x).2 ∈ B '' closedBall 0 1 → (e x).1 ∉ Icc l u} := by
    have h2 := ((hBc.preimage continuous_snd).inter (isClosed_Icc.preimage continuous_fst) :
      IsClosed {p : ℝ × CircleSphere | p.2 ∈ B '' closedBall 0 1 ∧ p.1 ∈ Icc l u})
    convert (h2.preimage he).isOpen_compl using 1
    ext x
    exact not_and.symm
  have hKU {l u : ℝ} (hl : τ 2 ≤ l) (hu : u ≤ τ 0 + 1) (x : X.part)
      (hx : x.1 ∈ K.core ∨ x.1 ∈ K'.core) (ht : X.ends.time x ≤ 0) :
      (e x).2 ∈ B '' closedBall 0 1 → (e x).1 ∉ Icc l u := by
    rw [he0 x ht]
    rintro - ⟨h2, h3⟩
    rcases hx with hx | hx
    exacts [(hKτ x hx).not_ge (hl.trans h2), (hKτ' x hx).not_ge (h3.trans hu)]
  have htU {l u : ℝ} (hl : τ 2 ≤ l) (hu : u ≤ τ 0 + 1) (x : X.part) (ht : 0 < X.ends.time x) :
      (e x).2 ∈ B '' closedBall 0 1 → (e x).1 ∉ Icc l u :=
    fun _ h2 => het x ht ⟨hl.trans h2.1, h2.2.trans hu⟩
  have hvp (x) (hx : x ∈ v.core) : r + 4 ≤ K.place x :=
    (hKv.le_place_of_mem_core hx).trans_eq (one_mul _)
  have hvp' (x) (hx : x ∈ v.core) : K'.place x ≤ -(r + 4) :=
    (one_mul _).symm.trans_le (hvK'.place_le_of_mem_core hx)
  have hC0 (x : X.part) (hx : x.1 ∈ C) :
      (e x).2 ∈ B '' closedBall 0 1 → τ 2 + 1 / 2 < (e x).1 ∧ (e x).1 ∉ Icc (τ 1) (τ 0 + 1) := by
    rw [he0 x (X.time_nonpos hr0 (hJ.2.1 _ hx) (hJ.2.2 _ hx))]
    exact hC _ hx
  have hv0 (x : X.part) (hx : x.1 ∈ v.core) :
      (e x).2 ∈ B '' closedBall 0 1 → (e x).1 ∈ Ioo (τ 1 + 1) (τ 0) := by
    rw [he0 x (X.time_nonpos hr0 (hvp _ hx) (hvp' _ hx))]
    exact hv _ hx
  have h2 := X.exists_isCompact_subset hr0 hJ.1 hJ.2.1 hJ.2.2 (hU (τ 1) (τ 0 + 1))
    (fun x hx h => (hC0 x hx h).2) (hKU (by linarith) le_rfl) (htU (by linarith) le_rfl)
  have h3 := X.exists_isCompact_subset hr0 v.isCompact_core hvp hvp' (hU (τ 2) (τ 1 + 1))
    (fun x hx h h' => (hv0 x hx h).1.not_ge h'.2) (hKU le_rfl (by linarith))
    (htU le_rfl (by linarith))
  obtain ⟨hZ₀, C₀, hC₀, hC₀i, hC₀t, hC₀U⟩ := h2
  obtain ⟨hZ₁, C₁, hC₁, hC₁i, hC₁t, hC₁U⟩ := h3
  have h4 := hP (C := ![C₀, C₁]) (Z := ![{x | x.1 ∈ C}, {x | x.1 ∈ v.core}])
    (Fin.forall_fin_two.2 ⟨hC₀, hC₁⟩) (Fin.forall_fin_two.2 ⟨hZ₀, hZ₁⟩) hC₀U hC₁U
    (fun x hx h => (hC0 x hx h).1) fun x hx h => (hv0 x hx h).2.trans (by linarith)
  have hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) :=
    ConeManifold.isLocallyDouble (D := D)
  exact Passage.exists_hasUnitSweeps hM rfl
    (fun x y => congrFun (congrFun differential_torusFloer x) y) (Fin.forall_fin_two.2 ⟨hC₀, hC₁⟩)
    (Fin.forall_fin_two.2 ⟨hC₀t, hC₁t⟩) h4 hL hKv hvK' hC₁i (fun _ h => h) hC₀i (fun _ h => h) hc hr
    hZ hZ'

end FurtherProofs.SkeinTriangle
