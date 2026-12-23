/-
The unit of the lower neck at a quadruple, one for each first corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledContinuity
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.LowerNeck
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.RotatedOne
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.TriangleSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedStrip

/-!
# The unit of the lower neck at a quadruple

A border of a triangle of index zero has an even number of unknowns and equations, and the parity
of such borders at three ends changes with an end by the parities of the ends.  So at a lower end
with fixed middle corners `θ`, `θ'` the corner of the neck and the last corner have parities that
depend on the first corner alone, and so does the product of the sign of the turn and of that of
the rotation (Ozsváth and Szabó, proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.triangleParity_eq_of_framing`: the parity at the angles of a triangle.
* `FloerTheory.RectangleSigns.exists_evenFraming_of_triangleSign`: such a framing along a triangle
  with a sign.
* `FloerTheory.RectangleSigns.exists_lowerUnit`: **the unit of the first corner**.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (SignFunction IsTriangleSignSystem IsTrianglePotential IsTriangleFraming
  IsNormalised IsTamedTriangleFamily FramedTriple endParity)
open FarFloer.ContactIndependence (IsOverTriangle triangleSections triangleTargets triangleForms
  triangleOperator)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **A framed triangle fixes the parity of its three angles**: the borders of normal forms at
the angles have the parity of a framing of its operator. -/
theorem triangleParity_eq_of_framing {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (ht : IsTriangleSignSystem s t) {I : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ZMod 2}
    (hI : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S f,
      IsTrianglePotential a b c S → IsTriangleFraming f S →
        ((f.m + f.n : ℕ) : ZMod 2) = I a b c)
    {Tα Tβ Tγ : Set X} {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    {F : FramedTriple (d := d) Tα Tβ Tγ} (hF : F.ExtendsLocally)
    {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ) {b : StripBorder d}
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    I (F.ab.angle x) (F.bc.angle y) (F.ac.angle v) = ((b.m + b.n : ℕ) : ZMod 2) := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hr₀ := hK.isOverTriangle_scaled hr m0
  have hc₀ := FarFloer.Signs.isComplexFamily_scaledFamily_zero K
  obtain ⟨k, G, hG, -⟩ := FarFloer.Signs.exists_triangle_gauge (Jab := fun _ => K 0)
    (Jbc := fun _ => K 0) (Jac := fun _ => K 0) hF hr₀ hc₀
  have hL := hK.continuousOn_triangleFieldMap_scaled hF hr
  have hR : ∀ τ ∈ Icc (0 : ℝ) 1, _ := fun τ hτ =>
    (hK.scaled hτ).realises hF (hK.isOverTriangle_scaled hr hτ)
  have hfred : ∀ τ ∈ Icc (0 : ℝ) 1, _ := fun τ hτ =>
    (hK.scaled hτ).isFredholm hF (hK.isOverTriangle_scaled hr hτ)
  obtain ⟨f, hf⟩ := (FarFloer.Signs.triangleSpaces d).exists_framing (hR 0 m0) (hfred 0 m0)
  have e := (FarFloer.Signs.triangleSpaces d).index_eq_of_continuousOn hR hfred hL m0 m1
  rw [(FarFloer.Signs.triangleSpaces d).index_eq_of_isFraming (hR 0 m0) (hfred 0 m0) hf,
    (FarFloer.Signs.triangleSpaces d).index_eq_of_isFraming (hR 1 m1) (hfred 1 m1) (f := b)
      (by
        show b.IsFraming (FarFloer.Signs.triangleScalingOperator r K 1) _ _ _
        rw [show FarFloer.Signs.triangleScalingOperator r K 1 = triangleOperator r K from
          hK.triangleOperator_scaled_one hr]
        exact hb)] at e
  obtain ⟨ha, hb', hc⟩ := FarFloer.Signs.isGeneric_corners (F := F) hr₀ 0
  rw [shiftEnd_zero] at hc
  have hk := hI _ _ _ ha hb' (hc.shiftEnd k) _ _ (hG.isTrianglePotential hr₀ hc₀)
    (hG.isTriangleFraming hr₀ hc₀ hf)
  rw [(FloerAnalysis.Orientation.changeBorder_level G _ f).1,
    (FloerAnalysis.Orientation.changeBorder_level G _ f).2,
    (ht.outgoing _ _ _ _ ha hb' hc (hc.shiftEnd k)).parity (I := I) hI ha hb' hc (hc.shiftEnd k),
    FarFloer.Signs.endParity_shiftEnd, CharTwo.add_self_eq_zero, add_zero] at hk
  rw [← hk]
  have e' := congrArg (fun n : ℤ => (n : ZMod 2)) e
  push_cast at e' ⊢
  simpa only [CharTwo.sub_eq_add, add_comm] using e'

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **A triangle with a sign has a framing with no unknown and no equation**, so an even one. -/
theorem exists_evenFraming_of_triangleSign {Tα Tβ Tγ : Set X}
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
    {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
    (o : FarFloer.ContactIndependence.TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : o.triangleSign K ψ u ≠ 0) :
    ∃ (r : StripRep d X) (b : StripBorder d), IsOverTriangle r K ψ ∧
      b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧ Even (b.m + b.n) := by
  unfold FarFloer.ContactIndependence.TriangleOrientation.triangleSign at h
  obtain ⟨-, -, -, r, b, hr, -, -, hm, hn, hb, -⟩ : ∃ ε, o.HasTriangleSign K ψ u ε := by
    split_ifs at h with h₁ h₂
    exacts [⟨1, h₁⟩, ⟨-1, h₂⟩, absurd rfl h]
  exact ⟨r, b, hr, hb, by simp [hm, hn]⟩

variable {Ta Tb Tc Td : Set X}

/-- The parities of the corner of the neck and of the last corner at the lower ends with given
first and middle corners, from the evenly framed triangles of the two families. -/
private theorem exists_parities {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (ht : IsTriangleSignSystem s t) {F : FramedQuadruple (d := d) Ta Tb Tc Td}
    (hF : F.ExtendsLocally) {K₃ K₄ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hK₃ : IsTamedTriangleFamily Tb Tc Td K₃) (hK₄ : IsTamedTriangleFamily Ta Tb Td K₄)
    (x θ θ' : X) :
    ∃ P Q : ZMod 2, ∀ (q v : X) (ψ₃ : TriangleClass Tb Tc Td θ θ' q)
      (ψ₄ : TriangleClass Ta Tb Td x q v) (r₃ r₄ : StripRep d X) (b₃ b₄ : StripBorder d),
      IsOverTriangle r₃ K₃ ψ₃ → IsOverTriangle r₄ K₄ ψ₄ →
      b₃.IsFraming (triangleOperator r₃ K₃) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
      b₄.IsFraming (triangleOperator r₄ K₄) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
      Even (b₃.m + b₃.n) → Even (b₄.m + b₄.n) →
        endParity (F.bd.angle q) = Q ∧ endParity (F.acd.ac.angle v) = P := by
  by_cases h : ∃ (q v : X) (ψ₃ : TriangleClass Tb Tc Td θ θ' q)
      (ψ₄ : TriangleClass Ta Tb Td x q v) (r₃ r₄ : StripRep d X) (b₃ b₄ : StripBorder d),
      IsOverTriangle r₃ K₃ ψ₃ ∧ IsOverTriangle r₄ K₄ ψ₄ ∧
      b₃.IsFraming (triangleOperator r₃ K₃) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧
      b₄.IsFraming (triangleOperator r₄ K₄) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧ Even (b₃.m + b₃.n) ∧ Even (b₄.m + b₄.n)
  swap
  · exact ⟨0, 0, fun q v ψ₃ ψ₄ r₃ r₄ b₃ b₄ h₁ h₂ h₃ h₄ h₅ h₆ =>
      (h ⟨q, v, ψ₃, ψ₄, r₃, r₄, b₃, b₄, h₁, h₂, h₃, h₄, h₅, h₆⟩).elim⟩
  obtain ⟨q₀, v₀, ψ₃₀, ψ₄₀, r₃₀, r₄₀, b₃₀, b₄₀, h₁₀, h₂₀, h₃₀, h₄₀, h₅₀, h₆₀⟩ := h
  refine ⟨endParity (F.acd.ac.angle v₀), endParity (F.bd.angle q₀),
    fun q v ψ₃ ψ₄ r₃ r₄ b₃ b₄ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  obtain ⟨I, hI⟩ := FarFloer.Signs.exists_triangleParity (d := d)
  obtain ⟨hθ, hθ', hq⟩ := FarFloer.Signs.mem_inter_of_isOverTriangle h₁
  obtain ⟨-, -, hq₀⟩ := FarFloer.Signs.mem_inter_of_isOverTriangle h₁₀
  obtain ⟨hx, -, hv⟩ := FarFloer.Signs.mem_inter_of_isOverTriangle h₂
  obtain ⟨-, -, hv₀⟩ := FarFloer.Signs.mem_inter_of_isOverTriangle h₂₀
  have gB := F.abc.bc.isGeneric θ hθ
  have gC := F.acd.bc.isGeneric θ' hθ'
  have gA := F.abc.ab.isGeneric x hx
  have gQ := F.bd.isGeneric q hq
  have gQ₀ := F.bd.isGeneric q₀ hq₀
  have gV := F.acd.ac.isGeneric v hv
  have gV₀ := F.acd.ac.isGeneric v₀ hv₀
  have i₃ := (triangleParity_eq_of_framing ht hI hF.bcd hK₃ h₁ h₃).trans
    (ZMod.natCast_eq_zero_iff_even.2 h₅)
  have i₃₀ := (triangleParity_eq_of_framing ht hI hF.bcd hK₃ h₁₀ h₃₀).trans
    (ZMod.natCast_eq_zero_iff_even.2 h₅₀)
  have i₄ := (triangleParity_eq_of_framing ht hI hF.abd hK₄ h₂ h₄).trans
    (ZMod.natCast_eq_zero_iff_even.2 h₆)
  have i₄₀ := (triangleParity_eq_of_framing ht hI hF.abd hK₄ h₂₀ h₄₀).trans
    (ZMod.natCast_eq_zero_iff_even.2 h₆₀)
  change I (F.abc.bc.angle θ) (F.acd.bc.angle θ') (F.bd.angle q) = 0 at i₃
  change I (F.abc.bc.angle θ) (F.acd.bc.angle θ') (F.bd.angle q₀) = 0 at i₃₀
  change I (F.abc.ab.angle x) (F.bd.angle q) (F.acd.ac.angle v) = 0 at i₄
  change I (F.abc.ab.angle x) (F.bd.angle q₀) (F.acd.ac.angle v₀) = 0 at i₄₀
  have e₁ := (ht.outgoing _ _ _ _ gB gC gQ₀ gQ).parity hI gB gC gQ₀ gQ
  rw [i₃, i₃₀, zero_add] at e₁
  have e₁' : endParity (F.bd.angle q) = endParity (F.bd.angle q₀) :=
    (CharTwo.add_eq_zero.1 e₁.symm).symm
  have e₂ := (ht.corner _ _ _ _ gQ gQ₀ gA gV₀).parity hI gQ gQ₀ gA gV₀
  rw [i₄₀, e₁', CharTwo.add_self_eq_zero, add_zero] at e₂
  have e₃ := (ht.outgoing _ _ _ _ gA gQ gV₀ gV).parity hI gA gQ gV₀ gV
  rw [i₄, e₂, zero_add] at e₃
  exact ⟨e₁', (CharTwo.add_eq_zero.1 e₃.symm).symm⟩

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **The unit of the lower neck**: a function of the first corner that at every lower end with
the middle corners `θ`, `θ'` is minus the sign of the turn times the sign of the rotations at the
angles of the second triangle. -/
theorem exists_lowerUnit
    (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
    (hneck : ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
      IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
        (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (ht : IsTriangleSignSystem s t) (hs : IsSignSystem s) (hins : IsNormalised s)
    (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
      IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
        (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
        ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
          (endParity a' + endParity a)).val))
    (hlast : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
      IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
        (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1)
    {F : FramedQuadruple (d := d) Ta Tb Tc Td} (hF : F.ExtendsLocally)
    {K₃ K₄ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK₃ : IsTamedTriangleFamily Tb Tc Td K₃)
    (hK₄ : IsTamedTriangleFamily Ta Tb Td K₄) (θ : ↥(Tb ∩ Tc)) (θ' : ↥(Tc ∩ Td)) :
    ∃ μ : ↥(Ta ∩ Tb) → ℤ, (∀ x, μ x = 1 ∨ μ x = -1) ∧
      ∀ (x : ↥(Ta ∩ Tb)) (q v : X) (ψ₃ : TriangleClass Tb Tc Td (θ : X) θ' q)
        (ψ₄ : TriangleClass Ta Tb Td (x : X) q v) (r₃ r₄ : StripRep d X)
        (b₃ b₄ : StripBorder d),
        IsOverTriangle r₃ K₃ ψ₃ → IsOverTriangle r₄ K₄ ψ₄ →
        b₃.IsFraming (triangleOperator r₃ K₃) (triangleSections d) (triangleTargets d)
          (triangleForms d) →
        b₄.IsFraming (triangleOperator r₄ K₄) (triangleSections d) (triangleTargets d)
          (triangleForms d) →
        Even (b₃.m + b₃.n) → Even (b₄.m + b₄.n) →
        ∀ (n σ : ℤ), IsTurnModelSign n (F.angles x θ θ' v n) (sgn (F.angles x θ θ' v n))
          (sgn (F.turned.angles θ θ' v x n)) σ →
          ∀ ρ : ℤ, IsRotatedTriangleSign t (F.abd.ab.angle x) (F.abd.bc.angle q)
            (F.abd.ac.angle v) ρ → -σ * ρ = μ x := by
  choose P Q hPQ using fun x : ↥(Ta ∩ Tb) =>
    exists_parities ht hF hK₃ hK₄ (x : X) (θ : X) (θ' : X)
  have gB := F.abc.bc.isGeneric _ θ.2
  have gC := F.acd.bc.isGeneric _ θ'.2
  choose μ hμ hμs using fun x : ↥(Ta ∩ Tb) => exists_lowerNeckUnit hsys hneck ht hs hfirst hlast
    hins (fun φ n hφ H hH B b hB hb => sgn_rotated_eq ht hsys hneck hφ n hH hB hb)
    (F.abc.ab.isGeneric _ x.2) gB gC (P x) (Q x)
  refine ⟨μ, hμ, fun x q v ψ₃ ψ₄ r₃ r₄ b₃ b₄ h₁ h₂ h₃ h₄ h₅ h₆ n σ hσ ρ hρ => ?_⟩
  obtain ⟨hQ, hP⟩ := hPQ x q v ψ₃ ψ₄ r₃ r₄ b₃ b₄ h₁ h₂ h₃ h₄ h₅ h₆
  rw [← turnedEnds_rotatedEnds_angles] at hσ
  exact hμs x n 0 0 _ _ (F.bd.isGeneric q (FarFloer.Signs.mem_inter_of_isOverTriangle h₁).2.2)
    (F.acd.ac.isGeneric v (FarFloer.Signs.mem_inter_of_isOverTriangle h₂).2.2) hQ hP σ ρ hσ
    (by rw [shiftEnd_zero, shiftEnd_zero]; exact hρ)

end FloerTheory.RectangleSigns

end
