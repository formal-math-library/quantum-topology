/-
The I-orientations of the product cobordism of a link with an arc that an almost complex structure
gives.
-/
import Canon.Lemmas.InstantonFloer.ComplexOrientation
import Canon.Lemmas.InstantonFloer.StructureSigns
import Canon.Lemmas.FurtherNotions.HopfInstanton.ProductCobordism
import Canon.Lemmas.FurtherNotions.InstantonSigns.ProductCobordism
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductCobordism

/-!
# The complex I-orientation of a product cobordism

Over the product cobordism of a link with an arc the connection between the base points is constant
if the model connection is the base point.  If the perturbation has no influence on its Hessian, its
operator is invertible, and transport compares the framings of this operator with those of the base
point.

## Main results

* `SingularInstanton.SobolevData.HasSigns.exists_hasFramingSigns`: signs of framings.
* `FurtherNotions.HopfInstanton.exists_hasBaseSigns`: the signs of the framings over the product
  cobordism.
-/

open scoped Quaternion
open SingularInstanton

noncomputable section

namespace SingularInstanton

/-- Framings with relative signs have signs, those relative to one of them. -/
theorem SobolevData.HasSigns.exists_hasFramingSigns {S : SobolevData} {D : PairPath → PairPath}
    (h : S.HasSigns D) {b₀ : Border PairPath PairPath} (hb₀ : S.IsFraming D b₀) :
    ∃ σ, S.HasFramingSigns D σ ∧ ∀ b, S.IsFraming D b → S.HasRelSign D b₀ b (σ b) := by
  choose! σ hσ using fun b (hb : S.IsFraming D b) => h.hasSteadySigns hb₀ hb
  exact ⟨σ, ⟨fun hb => (hσ _ hb).isUnit h.isLinear hb₀ hb, fun hb hb' =>
    ((hσ _ hb).symm h.isLinear).mul h.isLinear hb hb₀ hb' (hσ _ hb')⟩, hσ⟩

end SingularInstanton

namespace FurtherNotions.HopfInstanton

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- Over the complement of the link the orthogonal part of an almost complex structure is that of
the vector field. -/
theorem restrict_applyMatrix {S : Set (ℝ × ℍ[ℝ])} {a a' : AuxData Γ M} {c : CobordismData S a a'}
    {X X' : TangentField Γ.link} {j : AlmostComplexStructure S X X'} {J : Gram4}
    (hJ : j.IsOrthogonalPart c J) (u : Pair) :
    restrict Γ.complement (applyMatrix (fun x => -(J (-1) x).transpose) u) =
      restrict Γ.complement (complexStructure a.metric (unitField a.metric X.toFun) u) := by
  have hK {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) (i θ) : x ≠ toQuaternion (Γ.link i θ) :=
    fun e => hx.2 (Or.inl ⟨i, θ, e⟩)
  have h1 := hJ.ends₁ (-1) le_rfl
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ Γ.complement <;> simp only [restrict, Set.indicator, hx, if_true, if_false]
  exacts [(h1 x hx.1 (hK hx) u).1, (h1 x hx.1 (hK hx) u).2 k]

/-- **The signs of the framings** over the product cobordism, for which the border without unknowns
and equations has the sign `1`. -/
theorem exists_hasBaseSigns (a : AuxData Γ M) (hθ : a.basepoint = M)
    (ha : IsTame Γ.complement a.metric M a.perturbation)
    (h0 : IsNeutral Γ.complement a.metric M a.perturbation M) (X : TangentField Γ.link)
    (j : AlmostComplexStructure Γ.linkCylinder X X) {J : Gram4}
    (hJ : j.IsOrthogonalPart a.productCobordism J) (hj : ∀ t, J t = J (-1)) :
    ∃ σ ρ, (cylinderData Γ.complement a.metric).HasFramingSigns (endOperator Γ.complement a.metric
        a.perturbation (unitField a.metric X.toFun) a.basepoint) σ ∧
      HasBaseSigns a.productCobordism j σ σ ρ ∧
      ∀ e, e.m = 0 ∧ e.n = 0 → (cobordismSpaces a.productCobordism.complement
        a.productCobordism.metric).IsFraming (cobordismOperator a.productCobordism.complement
          a.productCobordism.metric a.productCobordism.perturbation
            a.productCobordism.baseConnection) e ∧ ρ e = 1 := by
  obtain ⟨-, -, h1, -, h2, h3, h4⟩ := a.isAdmissible
  have hM := h4
  rw [hθ] at hM
  have hA : a.productCobordism.baseConnection = fun _ => (0, M) := by
    funext t
    simp [CobordismData.baseConnection, reference, hθ, AuxData.productCobordism]
  have hs : (cobordismSpaces a.productCobordism.complement a.productCobordism.metric).HasSigns
      (cobordismOperator a.productCobordism.complement a.productCobordism.metric
        a.productCobordism.perturbation a.productCobordism.baseConnection) := by
    rw [a.complement_productCobordism]
    exact (ha.hasSigns_cobordismOperator h2 h1 h3 h4).1
  have hF {e : Border PairPath PairPath} := isFraming_productCobordism a ha hM h0 (e := e)
  rw [← hA] at hF
  set e₀ : Border PairPath PairPath := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  obtain ⟨he, he'⟩ := hF (e := e₀) ⟨rfl, rfl⟩
  obtain ⟨ρ, hρ, hρ'⟩ := hs.exists_hasFramingSigns he
  obtain ⟨hE, τ, hτ⟩ := a.hasSigns_endOperator ha X h4
  obtain ⟨σ, hσ, -⟩ := hE.exists_hasFramingSigns hτ
  have hc : a.productCobordism.IsProduct := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, hj'⟩ := hc.exists_hasBaseSigns ha j hJ hσ hσ
  refine ⟨σ, ρ, hσ, ⟨hρ, fun hs' => ?_, fun {b b₁ b₀ s} hb hb₁ hb₀ => ?_, hj'.hasProductSigns⟩,
    fun e h => ⟨(hF h).1, ?_⟩⟩
  · rcases Int.isUnit_iff.1 hs' with rfl | rfl
    · exact ⟨e₀, he, (hρ' e₀ he).unique he'⟩
    · obtain ⟨b, hb, h⟩ := SobolevData.exists_opposite hs.isLinear he
      exact ⟨b, hb, (hρ' b hb).unique (h.symm hs.isLinear)⟩
  · have h := hasTransportSign_productCobordism_iff a ha hM h0 X (restrict_applyMatrix hJ)
      (fun x hx => hJ.mul_self (-1) x hx.1) (b := b) (ρ := ρ b) (σ := s) (e := e₀) ⟨rfl, rfl⟩
      (hθ ▸ hb₁) (hθ ▸ hb₀) (hθ ▸ hσ.hasRelSign hb₁ hb₀)
    rw [← hA] at h
    rw [hJ.hasTransportSign_iff, show J = fun _ => J (-1) from funext hj, h hb (hρ' b hb),
      mul_comm (ρ b)]
  · obtain ⟨m, n, ψ, Q, K⟩ := e
    obtain ⟨rfl, rfl⟩ := h
    rw [Subsingleton.elim ψ Fin.elim0, Subsingleton.elim Q fun _ => Fin.elim0,
      Subsingleton.elim K 0]
    exact (hρ' e₀ he).unique he'

end FurtherNotions.HopfInstanton
