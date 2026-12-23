/-
The closure of a framed family of local systems.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Cover
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Family

/-!
# The closure of a framed family of local systems

Let `T'` be a framed family of local systems over an `R`-algebra `Q`, with a noetherian ring `R`,
which comes from a family over `R` if its frame is forgotten. Then `T'` comes from a framed family
over a subalgebra of `Q` that is closed in the stack of framed local systems over `R`: its
isomorphisms with a cover of the stack of local systems are a closed subscheme of the frames of the
cover. The group acts on it if it acts on `T'`.

* `ClassicalLanglands.BunG.TwoChartTorsor.closureRing`
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_closure`
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsStatement.OrbitClosure

variable {k H R P Q J W : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing P] [Algebra k P] [CommRing Q] [Algebra k Q] [Algebra R Q]
  [IsScalarTower k R Q] [CommRing J] [Algebra k J] [Algebra R J] [IsScalarTower k R J]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {w : C.A →ₐ[k] k} {f : Q →ₐ[R] J} {g : P →ₐ[k] J}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C Q} {U : TwoChartTorsor H C P}
  {V : TwoChartTorsor H C J} {DT : T.Connection F} {DT' : T'.Connection F} {DU : U.Connection F}
  {DV : V.Connection F} {c : Hom (IsScalarTower.toAlgHom k R Q) T T'}
  {a : Hom (f.restrictScalars k) T' V} {v : Hom g U V} {φ' : T'.FrameAt w} {φV : V.FrameAt w}

variable (f v φV) in
/-- The functions on the closure of a framed family. -/
abbrev closureRing : Subalgebra R Q :=
  baseHull f (coverMap v φV).range.val

section Closure

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsNoetherianRing R]

/-- **The closure of a framed family.** -/
theorem exists_closure (hF : F.IsDual) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hc : c.Carries DT DT')
    (hJ : IsUniversalPair a v DT' DU DV) (hφa : a.CarriesFrame φ' φV) :
    ∃ (N : TwoChartTorsor H C (closureRing f v φV)) (DN : N.Connection F) (φ : N.FrameAt w)
      (i : Hom ((closureRing f v φV).val.restrictScalars k) N T'), i.Carries DN DT' ∧
        i.CarriesFrame φ φ' ∧ IsClosedFamily R DN φ DU := by
  let θ : U.P.A →ₐ[k] J := φV.toAlgHom.comp v.map
  let Λ : R ⊗[k] U.P.A →ₐ[R] J := coverMap v φV
  have hθ (x) : θ x ∈ Λ.range := ⟨1 ⊗ₜ x, by simp [Λ, θ]⟩
  have hθ' (x) : θ (algebraMap _ U.P.A x) = g (valueAt P w x) :=
    (congrArg φV.toAlgHom (v.map_algebraMap x)).trans
      ((φV.apply_algebraMap _).trans (valueAt_map w g x))
  let s : Λ.range →ₐ[R] J := Λ.range.val
  let g' : P →ₐ[k] Λ.range := g.codRestrict (Λ.range.restrictScalars k) fun p ↦ by
    have := hθ (algebraMap (P ⊗[k] C.A) U.P.A (p ⊗ₜ 1))
    rwa [hθ', valueAt_tmul, map_one, one_smul] at this
  obtain ⟨U', ⟨v'⟩⟩ := U.exists_hom g'
  obtain ⟨DU', hv'⟩ := v'.exists_carries DU
  obtain ⟨b, hb⟩ := v'.exists_factor (χ := s.restrictScalars k) (χ' := g) rfl v
  obtain ⟨φU, hφU⟩ := v'.exists_frame (w := w) (θ.codRestrict (Λ.range.restrictScalars k) hθ)
    fun x ↦ Subtype.ext (hθ' x)
  have hb' : b.Carries DU' DV := hv'.of_comp hb hJ.carries_right
  have hφb : b.CarriesFrame φU φV := v'.carriesFrame_of_apply fun x ↦
    (congrArg φV.toAlgHom (DFunLike.congr_fun (congrArg (·.2.2) hb) x)).trans
      (congrArg Subtype.val (hφU x)).symm
  obtain ⟨N, DN, φ, i, χ, j, hχ, hij, hi, hφi, hj, hφj⟩ := exists_hull hF hμ (q := f)
    Subtype.val_injective hc (a := a) hJ.carries_left hb' (φT := φ') hφa hφb
  refine ⟨N, DN, φ, i, hi, hφi, fun {W} _ _ _ _ β gW VW DW p vW φW hβR hβ hW hφp ↦ ?_⟩
  obtain ⟨τ, ⟨hτβ, hτg, e, he₁, he₂⟩, -⟩ := hW.existsUnique j v' hj hv'
  have hτ : Function.Injective τ := by
    let _ := β.toRingHom.toAlgebra
    have : IsScalarTower k (closureRing f v φV) W :=
      .of_algebraMap_eq fun x ↦ (β.commutes x).symm
    have : Module.Flat (closureRing f v φV) W := hβ
    let ι₁ : Q →ₐ[k] Q ⊗[closureRing f v φV] W := Algebra.TensorProduct.includeLeft
    let ι₂ : W →ₐ[k] Q ⊗[closureRing f v φV] W :=
      (Algebra.TensorProduct.includeRight : W →ₐ[closureRing f v φV] _).restrictScalars k
    have hι : ι₂.comp β =
        ι₁.comp ((closureRing f v φV).val.restrictScalars k) := AlgHom.ext fun x ↦
      (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := Q) (B := W) x).symm
    obtain ⟨V', ⟨m⟩⟩ := VW.exists_hom ι₂
    obtain ⟨D', hm⟩ := m.exists_carries DW
    obtain ⟨t, ht⟩ := i.exists_factor hι (m.comp p)
    have ht' : t.Carries DT' D' := hi.of_comp ht (hm.comp hW.carries_left)
    obtain ⟨ζ, ⟨hζf, hζg, e', he₁', he₂'⟩, -⟩ := hJ.existsUnique t (m.comp vW) ht'
      (hm.comp hW.carries_right)
    have key : ι₂ = (ζ.comp (s.restrictScalars k)).comp τ := by
      refine (hW.existsUnique (m.comp p) (m.comp vW) (hm.comp hW.carries_left)
        (hm.comp hW.carries_right)).unique ⟨rfl, rfl, m, rfl, rfl⟩
        ⟨AlgHom.ext fun x ↦ ?_, AlgHom.ext fun x ↦ ?_, (e'.comp b).comp e, ?_, ?_⟩
      · have h₁ : τ (β x) = χ x := DFunLike.congr_fun hτβ x
        refine (congrArg (fun y ↦ ζ (s y)) h₁).trans ((congrArg ζ (hχ x)).trans ?_)
        exact (DFunLike.congr_fun hζf _).trans (DFunLike.congr_fun hι x).symm
      · exact (congrArg (fun y ↦ ζ (s y)) (DFunLike.congr_fun hτg x)).trans
          (DFunLike.congr_fun hζg x)
      · exact (Hom.maps_comp_congr (e₁ := e'.comp b) he₁ rfl).trans
          ((Hom.maps_comp_congr (e₁ := e') hij rfl).trans
            ((Hom.maps_comp_congr (h₁ := i) rfl he₁').trans ht))
      · exact (Hom.maps_comp_congr (e₁ := e'.comp b) he₂ rfl).trans
          ((Hom.maps_comp_congr (e₁ := e') hb rfl).trans he₂')
    have h₂ : Function.Injective ι₂ := Algebra.TensorProduct.includeRight_injective
      (R := closureRing f v φV) (A := Q) (B := W) Subtype.val_injective
    exact Function.Injective.of_comp (f := ζ.comp (s.restrictScalars k)) (by
      rw [← AlgHom.coe_comp, ← key]
      exact h₂)
  have hφe : e.CarriesFrame φW φU := p.carriesFrame_of_apply fun x ↦
    (congrArg φU.toAlgHom (DFunLike.congr_fun (congrArg (·.2.2) he₁) x)).trans ((hφj x).trans
      ((DFunLike.congr_fun hτβ _).symm.trans (congrArg τ (hφp x).symm)))
  have hcover (z : R ⊗[k] U.P.A) : s (τ (coverMap vW φW z)) = Λ z := by
    induction z with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul r x =>
      have h₁ : s (τ (algebraMap R W r)) = algebraMap R J r :=
        (congrArg (fun y ↦ s (τ y)) (hβR r).symm).trans
          ((congrArg s (DFunLike.congr_fun hτβ _)).trans ((hχ _).trans (f.commutes r)))
      have h₂ : s (τ (φW.toAlgHom (vW.map x))) = θ x :=
        (congrArg s ((hφe _).symm.trans ((congrArg φU.toAlgHom
          (DFunLike.congr_fun (congrArg (·.2.2) he₂) x)).trans (hφU x))))
      have h₃ : coverMap vW φW (r ⊗ₜ x) = algebraMap R W r * φW.toAlgHom (vW.map x) :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
      have h₄ : Λ (r ⊗ₜ x) = algebraMap R J r * θ x := Algebra.TensorProduct.lift_tmul _ _ _ _ _
      rw [h₃, h₄, map_mul, map_mul, h₁, h₂]
  intro x
  obtain ⟨z, hz⟩ := (τ x).2
  exact ⟨z, hτ (Subtype.ext ((hcover z).trans hz))⟩

end Closure

end ClassicalLanglands.BunG.TwoChartTorsor
