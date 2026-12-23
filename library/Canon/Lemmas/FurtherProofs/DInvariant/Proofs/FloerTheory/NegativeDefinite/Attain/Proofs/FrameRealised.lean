import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Classes.Proofs.FrameWindow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameDegree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameSign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.NullDomains

/-!
# The classes of triangles at one turn

At a turn of a pushed frame whose fillings are rational homology spheres, the periodic domain `P`
of least jump at the longitude has negative square `q`, every class of index zero and value `l` at
the first top raises the absolute degree by `(l² / q + 1) / 4` and twice its multiplicity, and a
property of two structures and a value that survives adding multiples of `2 q` holds for every
class of triangles as soon as it holds for members in every residue of the turns, as the classes
of one structure are joined by discs (Ozsváth and Szabó, Sections 8 and 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_least_negative`: the domain.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_degree_and_reduction_at_turn`:
  degrees and reduction. -/

open scoped Manifold ContDiff Real unitInterval

open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
  FloerAnalysis.Winding

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

/-- **The least domain.**  In a negative triple of rank one some periodic domain has negative
square and symmetrised pairings in the multiples of twice its square. -/
theorem exists_least_negative {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S}
    {l : Fin d} {z : S} (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    (hpos : 0 < algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det *
      (intersectionMatrix a b).det) {P₀ : S → ℤ} {q₀ : ℤ}
    (h₀ : HasIntersectionPairing a b c z P₀ P₀ q₀) (hne : q₀ ≠ 0) :
    ∃ (P : S → ℤ) (pa pb pc : Fin d → ℤ) (qP : ℤ),
      HasPeriodicBoundary a b c z P pa pb pc ∧ HasIntersectionPairing a b c z P P qP ∧ qP < 0 ∧
        (∀ R ra rb rc, HasPeriodicBoundary a b c z R ra rb rc → pc l ∣ rc l) ∧
        ∀ R, IsTriplyPeriodicDomain a b c z R → ∀ q q', HasIntersectionPairing a b c z P R q →
          HasIntersectionPairing a b c z R P q' → ∃ w, q + q' = 2 * qP * w := by
  obtain ⟨ja, jb, jc, -, -, -, hP₀, -, -⟩ := id h₀
  have hdet : (intersectionMatrix a b).det ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 : jc l ≠ 0 := fun h => by
    have e := pairing_mul_det hT hlike hbc h₀ hP₀ hP₀
    rw [h, mul_zero, mul_eq_zero] at e
    exact e.elim hne hdet
  obtain ⟨P, pa, pb, pc, hP, hp, hleast⟩ := exists_least_periodic hP₀ h0
  obtain ⟨qP, hqP⟩ :=
    IsTriplyPeriodicDomain.exists_intersectionPairing ⟨pa, pb, pc, hP⟩ ⟨pa, pb, pc, hP⟩
  have e := pairing_mul_det hT hlike hbc hqP hP hP
  have hqne : qP ≠ 0 := fun h => by
    rw [h, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero, neg_eq_zero] at e
    exact e.elim (fun e' => e'.elim (left_ne_zero_of_mul hpos.ne') hp) hp
  refine ⟨P, pa, pb, pc, qP, hP, hqP, square_neg_of_pos hT hlike hbc hpos hqP hqne, hleast,
    fun R ⟨ra, rb, rc, hR⟩ q q' hq hq' => ?_⟩
  obtain ⟨w, hw⟩ := hleast R ra rb rc hR
  refine ⟨w, mul_right_cancel₀ hdet ?_⟩
  rw [add_mul, pairing_mul_det hT hlike hbc hq hP hR, pairing_mul_det hT hlike hbc hq' hR hP, hw]
  linear_combination (-2 * w) * e

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q K : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

/-- **Degrees and reduction at one turn.**  The domain of least jump gives the degree of the
classes of index zero at the first top, and a property of structures and values which survives
translates holds for all classes when it holds for members in every residue of the turns. -/
theorem exists_degree_and_reduction_at_turn (h : IsPush F a w) (ha : 0 < a) {m i : ℕ}
    (hm : m ≤ a) (hi : i ≤ a) (ht : 0 < t) (hεw : 4 * ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10)))
    {hs : (h.frame ha hm).IsSmall Q K circ lo up ch q hε hε'}
    (hsi : (h.frame ha hi).IsSmall Q K circ lo up ch q hε hε')
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hm).quadruple hs hS hc)}
    {hz : pushPoint F w a i ∈ Δ.marked}
    {A₀ B₀ : Set M₀} {ι₀ : S → M₀} {A₁ B₁ : Set M₁} {ι₁ : S → M₁} {A₃ B₃ : Set M₃} {ι₃ : S → M₃}
    {w₃ : Fin 1 → M₃}
    {d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a i)) ι₀}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1) → ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a i)) ι₁}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2) → ∀ z, u z = u 0}
    (d₃ : IsComplexHeegaardDiagram o₃ (t + 1) 1 A₃ B₃
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).longitudeSystem ε k) w₃ ι₃)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) M₁) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {x' θ' v' : SymmetricProductSpace S (t + 1)}
    (ψ' : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x' θ' v')
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) :
    ∃ (P : S → ℤ) (pa pb pc : Fin (t + 1) → ℤ) (qP : ℤ),
      HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) P pa pb pc ∧
        HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) P P qP ∧
        qP < 0 ∧
        (∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) R ra rb rc →
            pc (Fin.last t) ∣ rc (Fin.last t)) ∧
        (∀ (x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator)
          (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator)
          (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
            (torus (range ∘ (h.frame ha hm).meridianSystem))
            (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x.1
            ((h.frame ha hm).topFirst ε) y.1) (l n : ℤ),
          HasTriangleChernPairing (pushPoint F w a i) ψ P l →
          IsTriangleIndex (range ∘ (h.frame ha hm).lower)
            (range ∘ (h.frame ha hm).meridianSystem)
            (range ∘ (h.frame ha hm).middleSystem hε hε') ψ 0 →
          IsTriangleMultiplicity (pushPoint F w a i) ψ n →
            deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁) y -
                deg (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀) x =
              ((l : ℚ) ^ 2 / qP + 1) / 4 + 2 * n) ∧
        ∀ (θ : SymmetricProductSpace S (t + 1))
          (Realised : Manifold.VectorFieldClass (𝓡 3) M₀ → Manifold.VectorFieldClass (𝓡 3) M₁ →
            ℤ → Prop),
        (∀ s s' l k, Realised s s' l → Realised s s' (l + 2 * qP * k)) →
        (∀ (x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator)
          (p : SymmetricProductSpace S (t + 1)), x.1 = p → ∃ (ι : Type) (v : ι → SymmetricProductSpace S (t + 1)) (turn : ι → ℤ)
            (pb₀ : Path p θ)
            (la : ∀ j, Path p (v j))
            (lb : ι → Path p θ) (lc : ∀ j, Path θ (v j)),
            (∀ r : ℤ, ∃ j, pb (Fin.last t) ∣ turn j - r) ∧
            (∀ r, pb₀ r ∈ torus (range ∘ (h.frame ha hm).meridianSystem)) ∧
            (∀ j r, la j r ∈ torus (range ∘ (h.frame ha hm).lower)) ∧
            (∀ j r, lc j r ∈ torus (range ∘ (h.frame ha hm).middleSystem hε hε')) ∧
            (∀ j (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (la j) =
              Circle.displacement (ClassExistence.productMap u) (lb j) +
                Circle.displacement (ClassExistence.productMap u) (lc j)) ∧
            (∀ j (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (lb j) =
              Circle.displacement (ClassExistence.productMap u) pb₀ + turn j * Circle.degree
                (u.comp ⟨(h.frame ha hm).meridianSystem (Fin.last t),
                  ((h.frame ha hm).isSmoothEmbedding_meridianSystem
                    (Fin.last t)).isEmbedding.continuous⟩)) ∧
            ∀ j, ∃ ψ₀ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
                (torus (range ∘ (h.frame ha hm).meridianSystem))
                (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p θ (v j),
              ∀ s s' (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
                  hs₁).Generator) l,
                x ∈ (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).spinGenerators s →
                y.1 = v j →
                y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
                  hs₁).spinGenerators s' →
                HasTriangleChernPairing (pushPoint F w a i) ψ₀ P l → Realised s s' l) →
        ∀ (s : Manifold.VectorFieldClass (𝓡 3) M₀) (s' : Manifold.VectorFieldClass (𝓡 3) M₁)
          (x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator)
          (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator)
          (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
            (torus (range ∘ (h.frame ha hm).meridianSystem))
            (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x.1 θ y.1) (l : ℤ),
          x ∈ (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).spinGenerators s →
          y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).spinGenerators s' →
          HasTriangleChernPairing (pushPoint F w a i) ψ P l → Realised s s' l := by
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  set G := h.frame ha hm with hG
  set zm := pushPoint F w a m
  set zi := pushPoint F w a i
  obtain ⟨hT, hzi, hT', hθ⟩ := frame_triples (rfl : (h.frame ha hi).lower = G.lower) rfl rfl rfl
    hsi (by linarith) (show ε ≤ w / 2 by linarith) hS hc
  change IsPointedTriple _ _ _ zi at hT
  change zi ∈ offTriple _ _ _ at hzi
  obtain ⟨hTm, hzm, -, -⟩ := frame_triples (rfl : G.lower = G.lower) rfl rfl rfl
    hs (by linarith) (show ε ≤ w / 2 by linarith) hS hc
  change IsPointedTriple _ _ _ zm at hTm
  change zm ∈ offTriple _ _ _ at hzm
  have hlike := algebraicIntersection_lower_middle hs
  have hbc := fun p r =>
    algebraicIntersection_meridian_middle_eq_zero G hε hs.lt_half hs.le_radius (i := p) (j := r)
  have hpos := crossing_mul_det_mul_det_pos hs hc d₀ hM₀ d₁ hM₁ d₃ hM₃ hcard
  have hab := det_ne_zero_of_isRationalHomologySphere hTm.2.1 hTm.2.2.1 hTm.2.2.2.2.1 d₀ hM₀
  obtain ⟨P₀, q₀, h₀, hne⟩ := exists_frame_periodic hs hS hc d₀ hM₀ d₁ hM₁ ψ'
  obtain ⟨P, pa, pb, pc, qP, hP, hqP, hneg, hleast, hdiv⟩ :=
    exists_least_negative hT hlike hbc hpos (hasIntersectionPairing_rebase (z' := zi) h₀) hne
  refine ⟨P, pa, pb, pc, qP, hP, hqP, hneg, hleast, fun x y ψ l n hl hμ hn => ?_,
    fun θ Realised hshift hmem s s' x y ψ l hx hy hl => ?_⟩
  · have hPm := hasIntersectionPairing_rebase (z' := zm) hqP
    have hlm := hasTriangleChernPairing_rebase hzi hzm hP.2.1 hl
    have hσ := isTripleSignature_neg_one hTm hlike hbc hpos hPm hneg.ne
    have e := deg_sub_at_pushPoint h ha hm hi ht (by linarith) hg hdeg hM₀ hM₁ hTm hT' hσ hPm hneg
      hθ hlm (fun R ra rb rc hR h0 => hasTriangleChernPairing_frame_null hs (by linarith)
        (show ε ≤ w / 2 by linarith) hS hc hab hPm hneg.ne ψ hR h0) hμ hn
    rw [e, hP.2.1]
    first
      | (push_cast; ring1)
      | (congr 3; push_cast; ring!)
  · refine realised_of_small (a := G.lower) (b := G.meridianSystem)
      (c := G.middleSystem hε hε') (θ := θ) (z := zi) (by omega) hT ⟨pa, pb, pc, hP⟩ hdiv
      (fun s => Subtype.val '' (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).spinGenerators s)
      (fun s' => Subtype.val '' (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
        hs₁).spinGenerators s')
      (fun s => ?_) (fun s' => ?_)
      (Small := fun x₀ v₀ ψ₀ => ∀ s s' l, x₀ ∈ Subtype.val ''
          (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).spinGenerators s →
        v₀ ∈ Subtype.val '' (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
          hs₁).spinGenerators s' →
        HasTriangleChernPairing zi ψ₀ P l → Realised s s' l)
      hshift (fun s s' _ _ ψ₀ l hx₀ hv₀ h₀ hl₀ => h₀ s s' l hx₀ hv₀ hl₀) ?_
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hl
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
      exact (SpinClass.mem_spinGenerators_iff_joined _ hu).1 hu'
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
      exact (SpinClass.mem_spinGenerators_iff_joined _ hu).1 hu'
    · rintro s₁ s₁' _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ χ
      obtain ⟨ι, v, turn, pb₀, la, lb, lc, hall, hb₀, hla, hlc, hsum, hturn, hreal⟩ := hmem u u.1 rfl
      obtain ⟨j, ⟨φ⟩⟩ := exists_member_joined_frame G hε hε' hT hP v turn hall pb₀ hb₀ la lb lc
        hla hlc hsum hturn χ
      let vj : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator :=
        ⟨v j, (la j).target ▸ hla j 1, (lc j).target ▸ hlc j 1⟩
      obtain ⟨s₂, hs₂, -⟩ := SpinClass.existsUnique_mem_spinGenerators _ vj
      have hjoined : u' ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
          hs₁).spinGenerators s₂ := (SpinClass.mem_spinGenerators_iff_joined _ hs₂).2 ⟨φ⟩
      have hvj : vj ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
          hs₁).spinGenerators s₁' :=
        (SpinClass.existsUnique_mem_spinGenerators _ u').unique hu' hjoined ▸ hs₂
      obtain ⟨ψ₀, hψ₀⟩ := hreal j
      refine ⟨u.1, ⟨u, hu, rfl⟩, v j, ⟨vj, hvj, rfl⟩, ψ₀, ?_⟩
      rintro r r' l₀ ⟨u₁, hu₁, e₁⟩ ⟨u₂, hu₂, e₂⟩ hl₀
      obtain rfl := Subtype.ext e₁
      exact hψ₀ r r' u₂ l₀ hu₁ e₂ hu₂ hl₀

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
