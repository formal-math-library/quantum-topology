/-
Two exchanges in a row, as morphisms between transitive systems of complexes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DoubleExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeHoms

/-!
# Composites of exchanges

Let the circles of a handlebody be exchanged for those of a second one, and these for those of a
third one.  When the product of the two top generators is a top generator for some families, the
composite of the morphisms of the two exchanges is the morphism of the exchange of the first circles
for the third ones.

## Main definitions

* `FurtherProofs.FloerNaturality.HaveComposites`: triangle maps that compose.

## Main results

* `FurtherProofs.FloerNaturality.HaveComposites.hom_comp`: the classes of the triangle maps;
* `FurtherProofs.FloerNaturality.exchangeHom_comp`: the morphisms.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}

section Classes

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N} {hij : i ≠ j} {hil : i ≠ l}
  {hio : i ≠ o} {hjl : j ≠ l} {hlo : l ≠ o} {hjo : j ≠ o} {hk : D.k = 1}

/-- The class of the maps for regular paths, when one regular path has a top generator. -/
theorem IsRuleHom.exists_eq {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)}
    {hS : IsDiscSetting (D.pair i j hij) f S₁} {hS' : IsDiscSetting (D.pair i l hil) f S₂}
    {g : PathMaps hij hil m f S₁ S₂} (hg : IsRuleHom m (IsTurnRule hjl m f S₁ S₂) hk hS hS' g)
    {Z : MarkedSurface D.Surface} {Δ : MultiAnalyticData D} {P Q R : MarkedPath Z}
    (hQ : (markedMultiData Z Δ).IsRegularPath 3 j l hjl Q) {θ}
    (hθ : IsTopGenerator (range ∘ (markedMulti D Z).curve j) (range ∘ (markedMulti D Z).curve l)
      ((markedMulti D Z).w m) Q θ) (hP : (markedMultiData Z Δ).IsRegularPath 3 i j hij P)
    (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R) :
    ∃ φ h, IsTurnRule hjl m f S₁ S₂ Z Δ P R φ ∧
      g Z ⟨_, lowPathOf S₁ hP⟩ ⟨_, lowPathOf S₂ hR⟩ = VariableComplex.homMk φ h := by
  obtain ⟨ψ, hψ⟩ := exists_isUpperMap_of_isTopGenerator (f := f) (markedPoint D Z i j '' S₁)
    (markedPoint D Z i l '' S₂) hP hQ hR hθ
  obtain ⟨φ, hφ⟩ := exists_isReadOn ψ
  obtain ⟨h, e⟩ := hg.eq_homMk (r := ⟨_, lowPathOf S₁ hP⟩) (q := ⟨_, lowPathOf S₂ hR⟩)
    (lowPathOf S₁ hP).2.1 (lowPathOf S₂ hR).2.1 ⟨ψ, hψ, hφ⟩
  exact ⟨φ, h, ⟨ψ, hψ, hφ⟩, e⟩

/-- On the marked surface `Z` the composites of the triangle maps from the first to the second upper
family with those from there to the third one are homotopic to those from the first to the third
one. -/
def HaveComposites (hij : i ≠ j) (hil : i ≠ l) (hio : i ≠ o) (hjl : j ≠ l) (hlo : l ≠ o)
    (hjo : j ≠ o) (m : Fin D.k) (f : Flavour) (S₁ : Set (D.Generator i j))
    (S₂ : Set (D.Generator i l)) (S₃ : Set (D.Generator i o)) (Z : MarkedSurface D.Surface)
    (Δ : MultiAnalyticData D) : Prop :=
  ∀ ⦃P R V : MarkedPath Z⦄
    ⦃φ : (markedPoint D Z i j '' S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint D Z i l '' S₂ × f.levels →₀ ZMod 2)⦄
    ⦃φ' : (markedPoint D Z i l '' S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint D Z i o '' S₃ × f.levels →₀ ZMod 2)⦄
    ⦃φ'' : (markedPoint D Z i j '' S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint D Z i o '' S₃ × f.levels →₀ ZMod 2)⦄,
    (markedMultiData Z Δ).IsRegularPath 3 i j hij P →
    (markedMultiData Z Δ).IsRegularPath 3 i l hil R →
    (markedMultiData Z Δ).IsRegularPath 3 i o hio V →
    IsUpperMap (markedMultiData Z Δ) m f hjl P R φ →
    IsUpperMap (markedMultiData Z Δ) m f hlo R V φ' →
    IsUpperMap (markedMultiData Z Δ) m f hjo P V φ'' →
      AreHomotopicAt (D := markedMulti D Z) m P V (φ' ∘ₗ φ) φ''

/-- **Two exchanges** compose when the product of the top generators is a top generator. -/
theorem IsDoubleExchange.haveComposites {T T' T'' T''' : Set (Fin N)}
    {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsDoubleExchange D m f T T' T'' T''' S)
    (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') (ho : o ∈ T''') {Z : MarkedSurface D.Surface}
    {Δ : MultiAnalyticData D} (hunit : HasTopImage (markedMultiData Z Δ) m hjl hlo hjo) :
    HaveComposites hij hil hio hjl hlo hjo m f (S i j) (S i l) (S i o) Z Δ :=
  fun _ _ _ _ _ _ hP hR hV hφ hφ' hφ'' => (H.marked Z).comp hi hj hl ho hunit hP hR hV hφ hφ' hφ''

/-- **The classes of triangle maps** that compose. -/
theorem HaveComposites.hom_comp {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)}
    {S₃ : Set (D.Generator i o)} {Z : MarkedSurface D.Surface} {Δ : MultiAnalyticData D}
    (H : HaveComposites hij hil hio hjl hlo hjo m f S₁ S₂ S₃ Z Δ)
    {hS : IsDiscSetting (D.pair i j hij) f S₁} {hS' : IsDiscSetting (D.pair i l hil) f S₂}
    {hS'' : IsDiscSetting (D.pair i o hio) f S₃} {g : PathMaps hij hil m f S₁ S₂}
    {g' : PathMaps hil hio m f S₂ S₃} {g'' : PathMaps hij hio m f S₁ S₃}
    (hg : IsRuleHom m (IsTurnRule hjl m f S₁ S₂) hk hS hS' g)
    (hg' : IsRuleHom m (IsTurnRule hlo m f S₂ S₃) hk hS' hS'' g')
    (hg'' : IsRuleHom m (IsTurnRule hjo m f S₁ S₃) hk hS hS'' g'')
    (hunit : HasTopImage (markedMultiData Z Δ) m hjl hlo hjo) (r q t) :
    g Z r q ≫ g' Z q t = g'' Z r t := by
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hio
  obtain ⟨Q, Q'', θ, θ'', -, hQ, hQ'', hθ, hθ'', ⟨Q', θ', -, hQ', hθ', -⟩, -⟩ := id hunit
  obtain ⟨φ, h, ⟨ψ, hψ, hφ⟩, e⟩ := hg.exists_eq hQ hθ hP hR
  obtain ⟨φ', h', ⟨ψ', hψ', hφ'⟩, e'⟩ := hg'.exists_eq hQ' hθ' hR hV
  obtain ⟨φ'', h'', ⟨ψ'', hψ'', hφ''⟩, e''⟩ := hg''.exists_eq hQ'' hθ'' hP hV
  rw [← hg.conj_comp_eq hg' r ⟨_, lowPathOf S₁ hP⟩ q ⟨_, lowPathOf S₂ hR⟩ t ⟨_, lowPathOf S₃ hV⟩,
    ← hg''.conj_eq r ⟨_, lowPathOf S₁ hP⟩ t ⟨_, lowPathOf S₃ hV⟩, e, e', e'',
    VariableComplex.homMk_comp]
  congr 2
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hij hio
    (comp_comp_eq hφ hφ') hφ'' (H hP hR hV hψ hψ' hψ''))

end Classes

variable {E : PointedDiagram} {m : Fin E.k} {S S' S'' : TupleSystem E}
  {Q Q' Q'' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ b₀' b₀'' : CircleFamily E}
  {R R' R'' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}

/-- **The morphisms of two exchanges** compose. -/
theorem exchangeHom_comp (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R)
    (hX' : IsExchangeClass m f S' S'' Q' Q'' a₀ b₀' b₀'' R')
    (hX'' : IsExchangeClass m f S S'' Q Q'' a₀ b₀ b₀'' R'') {a b b' b'' : CircleFamily E}
    (hc : AreFamilies E ![a, b, b', b'']) (h : R ![a, b, b'] ![0, 1, 2])
    (h' : R' ![a, b', b''] ![0, 1, 2]) (h'' : R'' ![a, b, b''] ![0, 1, 2])
    {Z : MarkedSurface E.Surface} {Δ : MultiAnalyticData hc.multi}
    (H : HaveComposites (D := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) m f (hc.gens S 0 1) (hc.gens S' 0 2)
      (hc.gens S'' 0 3) Z Δ)
    (hunit : HasTopImage (markedMultiData Z Δ) m (show (1 : Fin 4) ≠ 2 by decide)
      (show (2 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide))
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀ b₀')
    (u : CircleVertex m f S'' Q'' a₀ b₀'') :
    exchangeHom hX v w ≫ exchangeHom hX' w u = exchangeHom hX'' v u := by
  have hx := hc.crosses 0 1 (by decide)
  have hx' := hc.crosses 0 2 (by decide)
  have hx'' := hc.crosses 0 3 (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath S (hc.isDiagramFamily 0) (hc.isDiagramFamily 1) hx Z) :=
    nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' (hc.isDiagramFamily 0) (hc.isDiagramFamily 2) hx' Z) :=
    nonempty_pathDatum _ _
  obtain ⟨t⟩ : Nonempty (CirclePath S'' (hc.isDiagramFamily 0) (hc.isDiagramFamily 3) hx'' Z) :=
    nonempty_pathDatum _ _
  let s₁ : TurnVertex S S' R := ⟨a, b, b', _, _, _, hx, hx', h, Z, r, q⟩
  let s₂ : TurnVertex S' S'' R' := ⟨a, b', b'', _, _, _, hx', hx'', h', Z, q, t⟩
  let s₃ : TurnVertex S S'' R'' := ⟨a, b, b'', _, _, _, hx, hx'', h'', Z, r, t⟩
  have h₀ := hX.isExchanged h
  have h₀' := hX'.isExchanged h'
  have hk : E.k = 1 := h₀.choose_spec.choose_spec.2.2.fst.one
  have e : s₁.hom hX ≫ s₂.hom hX' = s₃.hom hX'' :=
    H.hom_comp (i := 0) (j := 1) (l := 2) (o := 3) (hij := by decide) (hil := by decide)
      (hio := by decide) (hk := hk)
      (hS := h₀.isDiscSetting_fst (i := 0) (j := 1) (hc := h₀.choose) (hij := by decide) rfl rfl)
      (hS' := h₀.isDiscSetting_snd (i := 0) (j := 2) (hc := h₀.choose) (hij := by decide) rfl rfl)
      (hS'' := h₀'.isDiscSetting_snd (i := 0) (j := 2) (hc := h₀'.choose) (hij := by decide) rfl
        rfl)
      (isRuleHom_turnMaps hc (i := 0) (j := 1) (l := 2) h₀)
      (isRuleHom_turnMaps hc (i := 0) (j := 2) (l := 3) h₀')
      (isRuleHom_turnMaps hc (i := 0) (j := 1) (l := 3) (hX''.isExchanged h'')) hunit r q t
  let x := s₁.source hX
  let y := s₁.target hX
  let z := s₂.target hX'
  have e₁ : exchangeHom hX x y = s₁.hom hX := exchangeHom_eq_hom hX s₁
  have e₂ : exchangeHom hX' y z = s₂.hom hX' := exchangeHom_eq_hom hX' s₂
  have e₃ : exchangeHom hX'' x z = s₃.hom hX'' := exchangeHom_eq_hom hX'' s₃
  have key : exchangeHom hX x w ≫ exchangeHom hX' w z = exchangeHom hX'' x z := by
    rw [← vertexIso_comp_exchangeHom hX' w y z, ← Category.assoc]
    refine (congrArg (· ≫ _) (exchangeHom_comp_vertexIso hX x w y)).trans ?_
    rw [e₁, e₂, e₃]
    exact e
  rw [← vertexIso_comp_exchangeHom hX v x w, ← exchangeHom_comp_vertexIso hX' w z u,
    ← vertexIso_comp_exchangeHom hX'' v x u, ← exchangeHom_comp_vertexIso hX'' x z u, ← key]
  simp only [Category.assoc]

end FurtherProofs.FloerNaturality
