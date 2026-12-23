/-
Exchanges of lower circles commute with exchanges of upper ones.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ComposedHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowExchangeHoms

/-!
# Exchanges on both sides

Let the lower circles of a pair of handlebodies be exchanged for those of another handlebody, and
the upper ones as well.  When the triangle maps of the two exchanges commute up to homotopy for some
families, the morphisms of the exchanges commute.

## Main definitions

* `FurtherProofs.FloerNaturality.HaveSquares`: triangle maps that commute.

## Main results

* `FurtherProofs.FloerNaturality.HaveSquares.hom_comm`: the classes of the triangle maps;
* `FurtherProofs.FloerNaturality.lowExchangeHom_comp_exchangeHom`: the morphisms.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}

section Classes

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N} {hij : i ≠ j} {hjl : j ≠ l}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {hlo : l ≠ o} {hk : D.k = 1}
  {S₁ : Set (D.Generator j l)} {S₂ : Set (D.Generator i l)} {S₃ : Set (D.Generator j o)}
  {S₄ : Set (D.Generator i o)} {hS : IsDiscSetting (D.pair j l hjl) f S₁}
  {hS₂ : IsDiscSetting (D.pair i l hil) f S₂} {hS₃ : IsDiscSetting (D.pair j o hjo) f S₃}
  {hS₄ : IsDiscSetting (D.pair i o hio) f S₄} {Z : MarkedSurface D.Surface}
  {Δ : MultiAnalyticData D}

/-- The class of the maps for regular paths, when one regular path of the two lower families has a
top generator. -/
theorem IsRuleHom.exists_low_eq {g : PathMaps hjl hil m f S₁ S₂}
    (hg : IsRuleHom m (IsLowTurnRule hij m f S₁ S₂) hk hS hS₂ g) {P Q R : MarkedPath Z}
    (hP : (markedMultiData Z Δ).IsRegularPath 3 i j hij P) {θ}
    (hθ : IsTopGenerator (range ∘ (markedMulti D Z).curve i) (range ∘ (markedMulti D Z).curve j)
      ((markedMulti D Z).w m) P θ) (hQ : (markedMultiData Z Δ).IsRegularPath 3 j l hjl Q)
    (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R) :
    ∃ φ h, IsLowTurnRule hij m f S₁ S₂ Z Δ Q R φ ∧
      g Z ⟨_, lowPathOf S₁ hQ⟩ ⟨_, lowPathOf S₂ hR⟩ = VariableComplex.homMk φ h := by
  obtain ⟨ψ, hψ⟩ := exists_isLowerMap_of_isTopGenerator (f := f) (markedPoint D Z j l '' S₁)
    (markedPoint D Z i l '' S₂) hP hQ hR hθ
  obtain ⟨φ, hφ⟩ := exists_isReadOn ψ
  obtain ⟨h, e⟩ := hg.eq_homMk (r := ⟨_, lowPathOf S₁ hQ⟩) (q := ⟨_, lowPathOf S₂ hR⟩)
    (lowPathOf S₁ hQ).2.1 (lowPathOf S₂ hR).2.1 ⟨ψ, hψ, hφ⟩
  exact ⟨φ, h, ⟨ψ, hψ, hφ⟩, e⟩

/-- On the marked surface `Z` the triangle maps from the lower family `j` to `i` and those from the
upper family `l` to `o` commute up to homotopy. -/
def HaveSquares (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hjo : j ≠ o) (hio : i ≠ o) (hlo : l ≠ o)
    (m : Fin D.k) (f : Flavour) (S₁ : Set (D.Generator j l)) (S₂ : Set (D.Generator i l))
    (S₃ : Set (D.Generator j o)) (S₄ : Set (D.Generator i o)) (Z : MarkedSurface D.Surface)
    (Δ : MultiAnalyticData D) : Prop :=
  ∀ ⦃R P' P V : MarkedPath Z⦄
    ⦃φ : (markedPoint D Z j l '' S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint D Z i l '' S₂ × f.levels →₀ ZMod 2)⦄
    ⦃φ' : (markedPoint D Z j o '' S₃ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint D Z i o '' S₄ × f.levels →₀ ZMod 2)⦄
    ⦃ψ : (markedPoint D Z j l '' S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint D Z j o '' S₃ × f.levels →₀ ZMod 2)⦄
    ⦃ψ' : (markedPoint D Z i l '' S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint D Z i o '' S₄ × f.levels →₀ ZMod 2)⦄,
    (markedMultiData Z Δ).IsRegularPath 3 j l hjl R →
    (markedMultiData Z Δ).IsRegularPath 3 i l hil P' →
    (markedMultiData Z Δ).IsRegularPath 3 j o hjo P →
    (markedMultiData Z Δ).IsRegularPath 3 i o hio V →
    IsLowerMap (markedMultiData Z Δ) m f hij R P' φ →
    IsLowerMap (markedMultiData Z Δ) m f hij P V φ' →
    IsUpperMap (markedMultiData Z Δ) m f hlo R P ψ →
    IsUpperMap (markedMultiData Z Δ) m f hlo P' V ψ' →
      AreHomotopicAt (D := markedMulti D Z) m R V (ψ' ∘ₗ φ) (φ' ∘ₗ ψ)

/-- **The classes of triangle maps** that commute. -/
theorem HaveSquares.hom_comm (H : HaveSquares hij hjl hil hjo hio hlo m f S₁ S₂ S₃ S₄ Z Δ)
    {g₁ : PathMaps hjl hil m f S₁ S₂} {g₂ : PathMaps hil hio m f S₂ S₄}
    {g₃ : PathMaps hjl hjo m f S₁ S₃} {g₄ : PathMaps hjo hio m f S₃ S₄}
    (hg₁ : IsRuleHom m (IsLowTurnRule hij m f S₁ S₂) hk hS hS₂ g₁)
    (hg₂ : IsRuleHom m (IsTurnRule hlo m f S₂ S₄) hk hS₂ hS₄ g₂)
    (hg₃ : IsRuleHom m (IsTurnRule hlo m f S₁ S₃) hk hS hS₃ g₃)
    (hg₄ : IsRuleHom m (IsLowTurnRule hij m f S₃ S₄) hk hS₃ hS₄ g₄) {T W : MarkedPath Z} {θ θ'}
    (hT : (markedMultiData Z Δ).IsRegularPath 3 i j hij T)
    (hθ : IsTopGenerator (range ∘ (markedMulti D Z).curve i) (range ∘ (markedMulti D Z).curve j)
      ((markedMulti D Z).w m) T θ) (hW : (markedMultiData Z Δ).IsRegularPath 3 l o hlo W)
    (hθ' : IsTopGenerator (range ∘ (markedMulti D Z).curve l) (range ∘ (markedMulti D Z).curve o)
      ((markedMulti D Z).w m) W θ') (r q q' t) : g₁ Z r q ≫ g₂ Z q t = g₃ Z r q' ≫ g₄ Z q' t := by
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨P', hP'⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hjo
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hio
  obtain ⟨φ₁, h₁, ⟨ψ₁, hψ₁, hφ₁⟩, e₁⟩ := hg₁.exists_low_eq hT hθ hR hP'
  obtain ⟨φ₂, h₂, ⟨ψ₂, hψ₂, hφ₂⟩, e₂⟩ := hg₂.exists_eq hW hθ' hP' hV
  obtain ⟨φ₃, h₃, ⟨ψ₃, hψ₃, hφ₃⟩, e₃⟩ := hg₃.exists_eq hW hθ' hR hP
  obtain ⟨φ₄, h₄, ⟨ψ₄, hψ₄, hφ₄⟩, e₄⟩ := hg₄.exists_low_eq hT hθ hP hV
  rw [← hg₁.conj_comp_eq hg₂ r ⟨_, lowPathOf S₁ hR⟩ q ⟨_, lowPathOf S₂ hP'⟩ t
    ⟨_, lowPathOf S₄ hV⟩, ← hg₃.conj_comp_eq hg₄ r ⟨_, lowPathOf S₁ hR⟩ q'
    ⟨_, lowPathOf S₃ hP⟩ t ⟨_, lowPathOf S₄ hV⟩, e₁, e₂, e₃, e₄, VariableComplex.homMk_comp,
    VariableComplex.homMk_comp]
  congr 2
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hjl hio
    (comp_comp_eq hφ₁ hφ₂) (comp_comp_eq hφ₃ hφ₄) (H hR hP' hP hV hψ₁ hψ₄ hψ₃ hψ₂))

end Classes

variable {E : PointedDiagram} {m : Fin E.k} {S₁ S₂ S₃ S₄ : TupleSystem E}
  {Q₁ Q₂ Q₃ Q₄ : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ a₀' b₀ b₀' : CircleFamily E}
  {R₁ R₂ R₃ R₄ : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}

/-- **Exchanges of lower circles commute with exchanges of upper ones.** -/
theorem lowExchangeHom_comp_exchangeHom (hX₁ : IsLowExchangeClass m S₁ S₂ Q₁ Q₂ a₀ a₀' b₀ R₁)
    (hX₂ : IsExchangeClass m f S₂ S₄ Q₂ Q₄ a₀' b₀ b₀' R₂)
    (hX₃ : IsExchangeClass m f S₁ S₃ Q₁ Q₃ a₀ b₀ b₀' R₃)
    (hX₄ : IsLowExchangeClass m S₃ S₄ Q₃ Q₄ a₀ a₀' b₀' R₄) {a a' b b' : CircleFamily E}
    (hc : AreFamilies E ![a', a, b, b']) (h₁ : R₁ ![b, a, a'] ![0, 1, 2])
    (h₂ : R₂ ![a', b, b'] ![0, 1, 2]) (h₃ : R₃ ![a, b, b'] ![0, 1, 2])
    (h₄ : R₄ ![b', a, a'] ![0, 1, 2]) {Z : MarkedSurface E.Surface} {Δ : MultiAnalyticData hc.multi}
    (H : HaveSquares (D := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) m f (hc.gens S₁ 1 2) (hc.gens S₂ 0 2)
      (hc.gens S₃ 1 3) (hc.gens S₄ 0 3) Z Δ) {T W : MarkedPath (M := hc.multi) Z} {θ θ'}
    (hT : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 0 1 (by decide) T)
    (hθ : IsTopGenerator (range ∘ (markedMulti hc.multi Z).curve 0)
      (range ∘ (markedMulti hc.multi Z).curve 1) ((markedMulti hc.multi Z).w m) T θ)
    (hW : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 2 3 (by decide) W)
    (hθ' : IsTopGenerator (range ∘ (markedMulti hc.multi Z).curve 2)
      (range ∘ (markedMulti hc.multi Z).curve 3) ((markedMulti hc.multi Z).w m) W θ')
    (v : CircleVertex m f S₁ Q₁ a₀ b₀) (w : CircleVertex m f S₂ Q₂ a₀' b₀)
    (w' : CircleVertex m f S₃ Q₃ a₀ b₀') (u : CircleVertex m f S₄ Q₄ a₀' b₀') :
    lowExchangeHom hX₁ v w ≫ exchangeHom hX₂ w u =
      exchangeHom hX₃ v w' ≫ lowExchangeHom hX₄ w' u := by
  have hx₁ := hc.crosses 1 2 (by decide)
  have hx₂ := hc.crosses 0 2 (by decide)
  have hx₃ := hc.crosses 1 3 (by decide)
  have hx₄ := hc.crosses 0 3 (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath S₁ (hc.isDiagramFamily 1) (hc.isDiagramFamily 2) hx₁ Z) :=
    nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S₂ (hc.isDiagramFamily 0) (hc.isDiagramFamily 2) hx₂ Z) :=
    nonempty_pathDatum _ _
  obtain ⟨q'⟩ : Nonempty (CirclePath S₃ (hc.isDiagramFamily 1) (hc.isDiagramFamily 3) hx₃ Z) :=
    nonempty_pathDatum _ _
  obtain ⟨t⟩ : Nonempty (CirclePath S₄ (hc.isDiagramFamily 0) (hc.isDiagramFamily 3) hx₄ Z) :=
    nonempty_pathDatum _ _
  let s₁ : LowTurnVertex S₁ S₂ R₁ := ⟨b, a, a', _, _, _, hx₁, hx₂, h₁, Z, r, q⟩
  let s₂ : TurnVertex S₂ S₄ R₂ := ⟨a', b, b', _, _, _, hx₂, hx₄, h₂, Z, q, t⟩
  let s₃ : TurnVertex S₁ S₃ R₃ := ⟨a, b, b', _, _, _, hx₁, hx₃, h₃, Z, r, q'⟩
  let s₄ : LowTurnVertex S₃ S₄ R₄ := ⟨b', a, a', _, _, _, hx₃, hx₄, h₄, Z, q', t⟩
  have k₁ := hX₁.isExchanged f h₁
  have k₄ := hX₄.isExchanged f h₄
  have hk : E.k = 1 := k₁.choose_spec.choose_spec.2.2.fst.one
  have e : s₁.hom hX₁ f ≫ s₂.hom hX₂ = s₃.hom hX₃ ≫ s₄.hom hX₄ f :=
    H.hom_comm (D := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3) (hk := hk)
      (S₁ := hc.gens S₁ 1 2) (S₂ := hc.gens S₂ 0 2) (S₃ := hc.gens S₃ 1 3) (S₄ := hc.gens S₄ 0 3)
      (hS := k₁.isDiscSetting_fst (i := 1) (j := 0) (hc := k₁.choose) (hij := by decide) rfl rfl)
      (hS₂ := k₁.isDiscSetting_snd (i := 2) (j := 0) (hc := k₁.choose) (hij := by decide) rfl rfl)
      (hS₃ := k₄.isDiscSetting_fst (i := 1) (j := 0) (hc := k₄.choose) (hij := by decide) rfl rfl)
      (hS₄ := k₄.isDiscSetting_snd (i := 2) (j := 0) (hc := k₄.choose) (hij := by decide) rfl rfl)
      (isRuleHom_lowTurnMaps hc (i := 0) (j := 1) (l := 2) k₁)
      (isRuleHom_turnMaps hc (i := 0) (j := 2) (l := 3) (hX₂.isExchanged h₂))
      (isRuleHom_turnMaps hc (i := 1) (j := 2) (l := 3) (hX₃.isExchanged h₃))
      (isRuleHom_lowTurnMaps hc (i := 0) (j := 1) (l := 3) k₄) hT hθ hW hθ' r q q' t
  let x := s₁.source (f := f) hX₁
  let y := s₁.target (f := f) hX₁
  let y' := s₃.target hX₃
  let z := s₂.target hX₂
  have e₁ : lowExchangeHom hX₁ x y = s₁.hom hX₁ f := lowExchangeHom_eq_hom hX₁ s₁
  have e₂ : exchangeHom hX₂ y z = s₂.hom hX₂ := exchangeHom_eq_hom hX₂ s₂
  have e₃ : exchangeHom hX₃ x y' = s₃.hom hX₃ := exchangeHom_eq_hom hX₃ s₃
  have e₄ : lowExchangeHom hX₄ y' z = s₄.hom hX₄ f := lowExchangeHom_eq_hom hX₄ s₄
  have key : lowExchangeHom hX₁ x w ≫ exchangeHom hX₂ w z =
      exchangeHom hX₃ x w' ≫ lowExchangeHom hX₄ w' z := by
    rw [← vertexIso_comp_exchangeHom hX₂ w y z, ← vertexIso_comp_lowExchangeHom hX₄ w' y' z,
      ← Category.assoc, ← Category.assoc]
    refine (congrArg (· ≫ _) (lowExchangeHom_comp_vertexIso hX₁ x w y)).trans
      (.trans ?_ (congrArg (· ≫ _) (exchangeHom_comp_vertexIso hX₃ x w' y')).symm)
    rw [e₁, e₂, e₃, e₄]
    exact e
  rw [← vertexIso_comp_lowExchangeHom hX₁ v x w, ← exchangeHom_comp_vertexIso hX₂ w z u,
    ← vertexIso_comp_exchangeHom hX₃ v x w', ← lowExchangeHom_comp_vertexIso hX₄ w' z u]
  have := congrArg (fun i => (vertexIso hX₁.isSided_fst hX₁.references_fst v x).hom ≫ i ≫
    (vertexIso hX₂.isSided_snd hX₂.references_snd z u).hom) key
  simpa only [Category.assoc] using this

end FurtherProofs.FloerNaturality
