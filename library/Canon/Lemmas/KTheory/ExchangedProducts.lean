/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ExchangedFactors
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pullback

/-!
# Exterior products and exchanges of factors

Exterior products of twisted classes commute with restriction to another group.  The exchange of
the last two factors of a product of classes in degree `-d` multiplies it by `(-1)^d`, and an
isomorphism of the first factor is one of the product.

## Main results

* `KTheory.CompactOperatorBundle.alongClass_degreeProduct`: restriction.
* `KTheory.CompactOperatorBundle.exists_exchange_degreeProduct`: the exchange of two factors.
* `KTheory.CompactOperatorBundle.exists_extend_degreeProduct`: isomorphisms of the first factor.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section square

variable {G K K' L X X' Y X'' H P P' Q P'' : Type*} [Group G] [TopologicalSpace G] [Group K]
  [TopologicalSpace K] [Group K'] [TopologicalSpace K'] [Group L] [TopologicalSpace L]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [TopologicalSpace Y] [MulAction K' Y] [ContinuousSMul K' Y]
  [TopologicalSpace X''] [MulAction L X''] [ContinuousSMul L X'']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  [TopologicalSpace Q] [MulAction K' Q] [TopologicalSpace P''] [MulAction L P'']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'}
  {σ : CompactOperatorBundle K' Y H Q} {τ'' : CompactOperatorBundle L X'' H P''}
  {ψ : K →* G} {χ : L →* K} {ψ' : K' →* G} {χ' : L →* K'} {f : X' → X} {F : P' → P}
  {f' : X'' → X'} {F' : P'' → P'} {g : Y → X} {E : Q → P} {g' : X'' → Y} {E' : P'' → Q}

/-- Pull-backs of classes along the two sides of a square agree. -/
theorem IsBundleMapAlong.pullClass_comm (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    (hψ : Continuous ψ) (hb' : IsBundleMapAlong χ τ'' τ' f' F') (hf' : IsProperMap f')
    (hχ : Continuous χ) (hc : IsBundleMapAlong ψ' σ τ g E) (hg : IsProperMap g)
    (hψ' : Continuous ψ') (hc' : IsBundleMapAlong χ' τ'' σ g' E') (hg' : IsProperMap g')
    (hχ' : Continuous χ') (h₁ : ∀ l, ψ (χ l) = ψ' (χ' l)) (h₂ : ∀ p, F (F' p) = E (E' p))
    (z : equivariantK0 τ.action) : hb'.pullClass hf' hχ (hb.pullClass hf hψ z) =
      hc'.pullClass hg' hχ' (hc.pullClass hg hψ' z) := by
  have hb'' : IsBundleMapAlong (ψ.comp χ) τ'' τ (f ∘ f') (F ∘ F') :=
    ⟨hb.continuous_map.comp hb'.continuous_map, fun p => (hb.proj_map _).trans
      (congrArg f (hb'.proj_map p)), fun p u => (congrArg F (hb'.map_act p u)).trans
        (hb.map_act _ u), fun k p => (congrArg F (hb'.map_smul k p)).trans (hb.map_smul _ _)⟩
  exact (hb.pullClass_pullClass hf hψ hb' hf' hχ hb'' (hf.comp hf') (hψ.comp hχ) (fun _ => rfl)
    (fun _ => rfl) z).trans (hc.pullClass_pullClass hg hψ' hc' hg' hχ' hb'' (hf.comp hf')
      (hψ.comp hχ) h₁ h₂ z).symm

end square

section change

variable {G K L X H P : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [Group L] [TopologicalSpace L] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {ω : L →ₜ* G} {φ : K →ₜ* G} {χ : L →ₜ* K}

omit [TopologicalSpace X] [ContinuousSMul G X] in
/-- The action through the composite of two homomorphisms. -/
theorem smul_change (h : ∀ l, ω l = φ (χ l)) (l : L) (x : Along ω X) :
    Along.mk φ (l • x).out = χ l • Along.mk φ x.out :=
  congrArg (· • x.out) (h l)

/-- A twisting for a group that acts through another one. -/
theorem isBundleMapAlong_change (h : ∀ l, ω l = φ (χ l)) :
    IsBundleMapAlong χ.toMonoidHom (τ.along ω) (τ.along φ) (fun x => Along.mk φ x.out)
      (fun p => Along.mk φ p.out) :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, smul_change h⟩

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [IsTopologicalGroup L] [CompactSpace L]

/-- The restriction of classes along the composite of two homomorphisms. -/
theorem pullClass_alongClass (h : ∀ l, ω l = φ (χ l)) (n : ℕ)
    {F : (τ.along ω).PullbackFrames
        (EquivariantMap.fst : EquivariantMap L (Suspended L (Along ω X) n) _) →
      (τ.along φ).PullbackFrames
        (EquivariantMap.fst : EquivariantMap K (Suspended K (Along φ X) n) _)}
    (hb : IsBundleMapAlong χ.toMonoidHom ((τ.along ω).suspension n) ((τ.along φ).suspension n)
      (suspendedBase L K (fun x => Along.mk φ x.out) n) F)
    (hF : ∀ p, (F p).1.2.out = p.1.2.out) (hp) (x : τ.TwistedKDegree n) :
    hb.pullClass hp χ.continuous (τ.alongClass φ n x).val = (τ.alongClass ω n x).val := by
  have hω : IsBundleMap (τ.along ω) (τ.along ω) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hφ : IsBundleMap (τ.along φ) (τ.along φ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e₁ := FurtherNotions.TwistedDegree.k0Map_eq_pullClass (hω.suspension continuous_id n)
    (isProperMap_id.prodMap isProperMap_id) x.val
  have e₂ := FurtherNotions.TwistedDegree.k0Map_eq_pullClass (hφ.suspension continuous_id n)
    (isProperMap_id.prodMap isProperMap_id) x.val
  refine (congrArg (hb.pullClass hp χ.continuous) e₂).trans (Eq.trans ?_ e₁.symm)
  refine IsBundleMapAlong.pullClass_pullClass _ _ _ hb hp _ _ _ _ h (fun p => ?_) x.val
  refine Subtype.ext (Prod.ext (hb.proj_map p).symm (hF p).symm)

end change

section restrict

variable {G G₁ G₂ K X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂] [Group K] [TopologicalSpace K]
  [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace P₂] [MulAction G₂ P₂]
  [TopologicalSpace P] [MulAction G P] {φ₁ : G →ₜ* G₁} {φ₂ : G →ₜ* G₂}
  {τ₁ : CompactOperatorBundle G₁ X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G₂ X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (Along φ₁ X₁ × Along φ₂ X₂) X}
  {χ : K →ₜ* G} {ω₁ : K →ₜ* G₁} {ω₂ : K →ₜ* G₂}

/-- The same map of a product of two spaces for a group that acts through the given one. -/
def _root_.KTheory.EquivariantMap.restrict (f : EquivariantMap G (Along φ₁ X₁ × Along φ₂ X₂) X)
    (h₁ : ∀ k, ω₁ k = φ₁ (χ k)) (h₂ : ∀ k, ω₂ k = φ₂ (χ k)) :
    EquivariantMap K (Along ω₁ X₁ × Along ω₂ X₂) (Along χ X) :=
  ⟨⟨fun q => Along.mk χ (f.1 (Along.mk φ₁ q.1.out, Along.mk φ₂ q.2.out)), f.1.continuous⟩,
    fun k q => (congrArg f.1 (Prod.ext (congrArg (· • q.1.out) (h₁ k))
      (congrArg (· • q.2.out) (h₂ k)))).trans
        (f.2 (χ k) (Along.mk φ₁ q.1.out, Along.mk φ₂ q.2.out))⟩

/-- The product of two twistings for a group that acts through the given one. -/
def Pairing.restrict (μ : Pairing (τ₁.along φ₁) (τ₂.along φ₂) τ f) (h₁ : ∀ k, ω₁ k = φ₁ (χ k))
    (h₂ : ∀ k, ω₂ k = φ₂ (χ k)) :
    Pairing (τ₁.along ω₁) (τ₂.along ω₂) (τ.along χ) (f.restrict h₁ h₂) :=
  μ.along (isBundleMapAlong_change h₁) (isBundleMapAlong_change h₂) fun _ => rfl

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [IsTopologicalGroup G₂] [CompactSpace G₂] [IsTopologicalGroup K] [CompactSpace K]

omit [IsTopologicalGroup K] [CompactSpace K] in
/-- The exterior product is a product of the suspended classes. -/
theorem Pairing.isProduct_of_degreeProduct_eq (μ : Pairing (τ₁.along φ₁) (τ₂.along φ₂) τ f)
    (hf : IsHomeomorph f.1) {a b : ℕ} {x : τ₁.TwistedKDegree a} {y : τ₂.TwistedKDegree b}
    {z : τ.TwistedKDegree (a + b)} (h : μ.degreeProduct hf a b x y = z) :
    (μ.suspended a b).IsProduct (τ₁.alongClass φ₁ a x).val (τ₂.alongClass φ₂ b y).val z.val :=
  ((μ.suspended a b).exteriorProduct_eq_iff (EquivariantMap.isHomeomorph_suspended hf a b)
    (τ₁.alongClass φ₁ a x) (τ₂.alongClass φ₂ b y) z).1 h

/-- **Exterior products commute with restriction** to another group. -/
theorem alongClass_degreeProduct (μ : Pairing (τ₁.along φ₁) (τ₂.along φ₂) τ f)
    (h₁ : ∀ k, ω₁ k = φ₁ (χ k)) (h₂ : ∀ k, ω₂ k = φ₂ (χ k)) (hf : IsHomeomorph f.1) (a b : ℕ)
    (x : τ₁.TwistedKDegree a) (y : τ₂.TwistedKDegree b) :
    (μ.restrict h₁ h₂).degreeProduct (f := f.restrict h₁ h₂) hf a b x y =
      τ.alongClass χ (a + b) (μ.degreeProduct hf a b x y) := by
  have hs := EquivariantMap.isHomeomorph_suspended hf a b
  have hs' := EquivariantMap.isHomeomorph_suspended (f := f.restrict h₁ h₂) hf a b
  have key := ((μ.suspended a b).exteriorProduct_eq_iff hs (τ₁.alongClass φ₁ a x)
    (τ₂.alongClass φ₂ b y) (μ.degreeProduct hf a b x y)).1 rfl
  refine (((μ.restrict h₁ h₂).suspended a b).exteriorProduct_eq_iff hs'
    (τ₁.alongClass ω₁ a x) (τ₂.alongClass ω₂ b y) _).2 ?_
  have hχ : IsBundleMap (τ.along χ) (τ.along χ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e := FurtherNotions.TwistedDegree.k0Map_eq_pullClass (hχ.suspension continuous_id (a + b))
    (isProperMap_id.prodMap isProperMap_id) (μ.degreeProduct hf a b x y).val
  exact key.pullClass_eq (μ' := (μ.restrict h₁ h₂).suspended a b) hs' rfl rfl (fun _ _ => rfl)
    (pullClass_alongClass h₁ a ((isBundleMapAlong_change h₁).suspension continuous_id
      (smul_change h₁) a) (fun _ => rfl)
        (isProperMap_suspendedBase isProperMap_id a) x)
    (pullClass_alongClass h₂ b ((isBundleMapAlong_change h₂).suspension continuous_id
      (smul_change h₂) b) (fun _ => rfl)
        (isProperMap_suspendedBase isProperMap_id b) y) e.symm

end restrict

section exchange

variable {G G₀ G₁ K X X₀ X₁ Z H H₀ H₁ H₂ P P₀ P₁ P₂ : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [CompactSpace G₀]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₀] [MulAction G₀ X₀] [ContinuousSMul G₀ X₀]
  [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z] [T2Space Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₀] [MulAction G₀ P₀]
  [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace P₂] [MulAction K P₂]
  {α : G₁ →ₜ* G₀} {β : G₁ →ₜ* G} {γ : K →ₜ* G₁} {δ : K →ₜ* G}
  {t : CompactOperatorBundle G X H P} {C : CompactOperatorBundle G₀ X₀ H₀ P₀}
  {B : CompactOperatorBundle G₁ X₁ H₁ P₁} {A : CompactOperatorBundle K Z H₂ P₂}
  {f : EquivariantMap G₁ (Along α X₀ × Along β X) X₁}
  {g : EquivariantMap K (Along γ X₁ × Along δ X) Z}

/-- **The exchange of the last two factors** of a product of classes. -/
theorem exists_exchange_degreeProduct (μ : Pairing (C.along α) (t.along β) B f)
    (ν : Pairing (B.along γ) (t.along δ) A g) (hf : IsHomeomorph f.1) (hg : IsHomeomorph g.1)
    {σ : K →ₜ* K} (h₀ : ∀ k, α (γ k) = α (γ (σ k))) (h₁ : ∀ k, δ k = β (γ (σ k)))
    (h₂ : ∀ k, β (γ k) = δ (σ k)) {h : Z → Along σ Z} (hp : IsProperMap h)
    (hh : ∀ x₀ x₁ x₂, h (g.1 (f.1 (x₀, x₁), x₂)) = g.1 (f.1 (x₀, x₂), x₁)) :
    ∃ (F : P₂ → Along σ P₂) (hF : IsBundleMap A (A.along σ) h F), ∀ (n d : ℕ)
      (u : C.TwistedKDegree n) (x y : t.TwistedKDegree d),
        hF.classMap hp (n + d + d)
          (ν.degreeProduct hg (n + d) d (μ.degreeProduct hf n d u y) x) =
            (-1 : ℤ) ^ d • ν.degreeProduct hg (n + d) d (μ.degreeProduct hf n d u x) y := by
  let μ₁ := μ.restrict (χ := γ) (ω₁ := α.comp γ) (ω₂ := β.comp γ) (fun _ => rfl) fun _ => rfl
  let μ₂ := μ.restrict (χ := γ.comp σ) (ω₁ := α.comp γ) (ω₂ := δ) h₀ h₁
  let ν₂ := ν.restrict (χ := σ) (ω₁ := γ.comp σ) (ω₂ := β.comp γ) (fun _ => rfl) h₂
  obtain ⟨F, hF, hc⟩ := Pairing.exists_exchangeMap μ₁ ν μ₂ ν₂ hf hg hf hg hp
    fun x₀ x₁ x₂ => (hh _ _ _).symm
  refine ⟨F, hF, fun n d u x y => Subtype.ext ?_⟩
  have hF' : IsBundleMapAlong (MonoidHom.id K) A (A.along σ) h F :=
    ⟨hF.continuous_map, hF.proj_map, hF.map_act, hF.map_smul⟩
  have hb := hF'.suspension hp.continuous
    (fun k x => FurtherNotions.TwistedDegree.map_smul_of_isBundleMap hF k x) (n + d + d)
  have e := hc n d _ hb (fun _ => rfl)
    (μ₁.isProduct_of_degreeProduct_eq hf
      (alongClass_degreeProduct μ (fun _ => rfl) (fun _ => rfl) hf n d u x))
    (ν.isProduct_of_degreeProduct_eq hg rfl)
    (μ₂.isProduct_of_degreeProduct_eq hf (alongClass_degreeProduct μ h₀ h₁ hf n d u y))
    (ν₂.isProduct_of_degreeProduct_eq hg
      (alongClass_degreeProduct ν (fun _ => rfl) h₂ hg (n + d) d _ x))
  have hσ : IsBundleMap (A.along σ) (A.along σ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  generalize (-1 : ℤ) ^ d = m at e ⊢
  refine Eq.trans ?_ (e.trans (AddSubgroup.coe_zsmul _ _ _).symm)
  generalize ν.degreeProduct hg (n + d) d (μ.degreeProduct hf n d u y) x = w
  have e₁ := FurtherNotions.TwistedDegree.k0Map_eq_pullClass (hF.suspension hp.continuous (n + d + d))
    (hp.prodMap isProperMap_id) w.val
  have e₂ := FurtherNotions.TwistedDegree.k0Map_eq_pullClass (hσ.suspension continuous_id (n + d + d))
    (isProperMap_id.prodMap isProperMap_id) w.val
  exact e₁.trans ((IsBundleMapAlong.pullClass_pullClass _ _ _ hb _ _ _ _ _ (fun _ => rfl)
    (fun _ => rfl) w.val).symm.trans (congrArg (hb.pullClass _ _) e₂.symm))

end exchange

section extend

variable {G G₀ K X X₀ Z H H₀ H₁ P P₀ P₁ : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [CompactSpace G₀]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₀] [MulAction G₀ X₀] [ContinuousSMul G₀ X₀]
  [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₀] [MulAction G₀ P₀]
  [TopologicalSpace P₁] [MulAction K P₁] {α : K →ₜ* G₀} {β : K →ₜ* G}
  {t : CompactOperatorBundle G X H P} {C : CompactOperatorBundle G₀ X₀ H₀ P₀}
  {B : CompactOperatorBundle K Z H₁ P₁} {f : EquivariantMap K (Along α X₀ × Along β X) Z}

/-- **An isomorphism of the first factor** of a product. -/
theorem exists_extend_degreeProduct (μ : Pairing (C.along α) (t.along β) B f)
    (hf : IsHomeomorph f.1) {ρ : G₀ →ₜ* G₀} {σ : K →ₜ* K} (h₀ : ∀ k, α (σ k) = ρ (α k))
    (h₁ : ∀ k, β (σ k) = β k) {h : X₀ → Along ρ X₀} (hp : IsProperMap h) {F : P₀ → Along ρ P₀}
    (hF : IsBundleMap C (C.along ρ) h F) {h' : Z → Along σ Z} (hp' : IsProperMap h')
    (hh : ∀ x y, h' (f.1 (x, y)) = f.1 (Along.mk α (h x.out).out, y)) :
    ∃ (F' : P₁ → Along σ P₁) (hF' : IsBundleMap B (B.along σ) h' F'), ∀ (n d : ℕ)
      (u v : C.TwistedKDegree n) (m : ℤ) (x : t.TwistedKDegree d), hF.classMap hp n v = m • u →
        hF'.classMap hp' (n + d) (μ.degreeProduct hf n d v x) = m • μ.degreeProduct hf n d u x := by
  have hα : IsBundleMapAlong σ.toMonoidHom (C.along α) (C.along α)
      (fun x => Along.mk α (h x.out).out) (fun p => Along.mk α (F p.out).out) :=
    ⟨hF.continuous_map, fun p => hF.proj_map p.out, fun p u => hF.map_act p.out u, fun k p =>
      (hF.map_smul (α k) p.out).trans (congrArg (· • (F p.out).out) (h₀ k).symm)⟩
  have hβ : IsBundleMapAlong σ.toMonoidHom (t.along β) (t.along β)
      (fun x => Along.mk β x.out) (fun p => Along.mk β p.out) :=
    isBundleMapAlong_change fun k => (h₁ k).symm
  have hx₀ : ∀ k (x : Along α X₀), Along.mk α (h (k • x).out).out =
      σ k • Along.mk α (h x.out).out := fun k x =>
    (FurtherNotions.TwistedDegree.map_smul_of_isBundleMap hF (α k) x.out).trans
      (congrArg (fun g => g • (h x.out).out) (h₀ k).symm)
  let f' : EquivariantMap K (Along α X₀ × Along β X) (Along σ Z) :=
    ⟨⟨fun q => Along.mk σ (f.1 (Along.mk α (h q.1.out).out, q.2)), by
      exact f.1.continuous.comp ((hp.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
      fun k q => (congrArg f.1 (Prod.ext (hx₀ k q.1)
        (congrArg (fun g => g • q.2.out) (h₁ k).symm))).trans (f.2 (σ k) _)⟩
  let μ' : Pairing (C.along α) (t.along β) (B.along σ) f' := μ.along hα hβ fun _ => rfl
  obtain ⟨F', hF', hFF⟩ := μ.exists_isBundleMap μ' hf rfl (h := h') fun q => (hh q.1 q.2).symm
  refine ⟨F', hF', fun n d u v m x hv => Subtype.ext ?_⟩
  have hs := EquivariantMap.isHomeomorph_suspended hf n d
  have hα' := hα.suspension hp.continuous hx₀ n
  have hα₀ : IsBundleMap (C.along α) (C.along α) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e₁ : hα'.pullClass (isProperMap_suspendedBase hp n) σ.continuous (C.alongClass α n v).val =
      m • (C.alongClass α n u).val := by
    have hαs := FurtherNotions.TwistedDegree.isBundleMapAlong_out (hα₀.suspension continuous_id n)
    have hFs := FurtherNotions.TwistedDegree.isBundleMapAlong_out (hF.suspension hp.continuous n)
    have e (c : C.TwistedKDegree n) : (C.alongClass α n c).val =
        hαs.pullClass (isProperMap_id.prodMap isProperMap_id) α.continuous c.val :=
      FurtherNotions.TwistedDegree.k0Map_eq_pullClass (hα₀.suspension continuous_id n) _ c.val
    have e' : (hF.classMap hp n v).val =
        hFs.pullClass (hp.prodMap isProperMap_id) ρ.continuous v.val :=
      FurtherNotions.TwistedDegree.k0Map_eq_pullClass (hF.suspension hp.continuous n) _ v.val
    refine (congrArg (hα'.pullClass _ _) (e v)).trans ((hαs.pullClass_comm _ _ hα' _ _ hFs
      (hp.prodMap isProperMap_id) ρ.continuous hαs (isProperMap_id.prodMap isProperMap_id)
      α.continuous h₀ (fun _ => rfl) v.val).trans ((congrArg (hαs.pullClass _ _) e'.symm).trans
        ((e _).symm.trans ((congrArg (fun c => (C.alongClass α n c).val) hv).trans
          ((congrArg TwistedKDegree.val (map_zsmul (C.alongClass α n) m u)).trans
            (AddSubgroup.coe_zsmul _ _ _))))))
  have e₂ := pullClass_alongClass (τ := t) (fun k => (h₁ k).symm) d
    (hβ.suspension continuous_id (smul_change fun k => (h₁ k).symm) d)
    (fun _ => rfl) (isProperMap_suspendedBase isProperMap_id d) x
  have e₃ := FurtherNotions.TwistedDegree.k0Map_eq_pullClass (hF'.suspension hp'.continuous (n + d))
    (hp'.prodMap isProperMap_id) (μ.degreeProduct hf n d v x).val
  have key := (μ.isProduct_of_degreeProduct_eq hf (x := v) (y := x) rfl).pullClass_eq
    (μ' := μ.suspended n d) hs rfl rfl (fun p q => Subtype.ext (Prod.ext (Prod.ext
      (hh p.1.1.1 q.1.1.1) rfl) (hFF p.1.2 q.1.2))) e₁ e₂ e₃.symm
  exact (key.unique ((μ.isProduct_of_degreeProduct_eq hf (x := u) (y := x) rfl).zsmul_fst m)).trans
    (AddSubgroup.coe_zsmul _ _ _).symm

end extend

end KTheory.CompactOperatorBundle
