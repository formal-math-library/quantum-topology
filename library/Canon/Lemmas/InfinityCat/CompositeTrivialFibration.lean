/-
Composite algebras along trivial fibrations: algebras and colimits.
-/
import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.InitialHorn

/-!
# Algebras and their colimits along trivial fibrations

For a trivial fibration `φ : X' ⟶ X` and a map `p : X ⟶ S` the coCartesian edges of `φ ≫ p` are
the edges over those of `p`.  So over the base `N((Δⁿ)ᵒᵖ)` algebras, active pushforwards and the
colimits that make an algebra composite correspond.

## Main results

* `InfinityCat.isCoCartesianEdge_comp_iff_of_rlp`
* `InfinityCat.isDeltaAlg_comp_iff_of_rlp`, `InfinityCat.isActivePushforward_comp_iff_of_rlp`
* `InfinityCat.DeltaAlg.exists_composite_comp_iff_of_rlp`
* `InfinityCat.DeltaAlg.isComposite_comp_iff_of_rlp_of_structure`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X X' S : SSet.{u}} {φ : X' ⟶ X}

/-- A trivial fibration lifts a map of its base extending a given lift on a simplicial subset. -/
theorem exists_lift_of_rlp_mono (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (a : A ⟶ X') (b : B ⟶ X) (w : a ≫ φ = i ≫ b) :
    ∃ l : B ⟶ X', i ≫ l = a ∧ l ≫ φ = b := by
  have := hφ i (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq a i φ b := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The first edge of a horn is a subobject. -/
instance mono_hornInitialEdge (n : ℕ) :
    Mono (SSet.yonedaEquiv.symm (hornInitialEdge.{u} n) : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u})) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro a b h
  refine stdSimplex.ext _ _ fun j => ?_
  have h' := congrArg
    (fun z : (Λ[n + 2, 0] : SSet.{u}).obj d => (stdSimplex.asOrderHom z.1 j : ℕ)) h
  revert h'
  show (_ : ℕ) = (_ : ℕ) → _
  generalize ha : stdSimplex.asOrderHom a j = i
  generalize hb : stdSimplex.asOrderHom b j = i'
  intro h'
  have key : ∀ (z : (Δ[1] : SSet.{u}).obj d) (k : Fin 2), stdSimplex.asOrderHom z j = k →
      (stdSimplex.asOrderHom
        ((SSet.yonedaEquiv.symm (hornInitialEdge.{u} n)).app d z).1 j : ℕ) = k := by
    rintro z k rfl
    change ((![0, 1] : Fin 2 → Fin (n + 3)) (stdSimplex.asOrderHom z j) : ℕ) = _
    generalize stdSimplex.asOrderHom z j = k
    fin_cases k <;> rfl
  rw [key a i ha, key b i' hb] at h'
  exact (ha.trans (Fin.ext h')).trans hb.symm

/-- The map between fibres over a vertex given by a map over the base. -/
abbrev fibreComp (φ : X' ⟶ X) (p : X ⟶ S) (s : S _⦋0⦌) :
    (fibre (φ ≫ p) s : SSet.{u}) ⟶ fibre p s :=
  (fibre p s).fromPreimage φ

/-- A trivial fibration is surjective on vertices. -/
theorem exists_vertex_app_eq_of_rlp (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (x : X _⦋0⦌) : ∃ y, φ.app _ y = x := by
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono hφ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to X') (SSet.yonedaEquiv.symm x)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨SSet.yonedaEquiv l, by rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]⟩

section

variable (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
include hφ

/-- Horns with first edge `e` lift for `φ ≫ p` exactly when those with first edge `φ e` lift
for `p`. -/
theorem liftsInitialHorn_comp_iff_of_rlp (p : X ⟶ S) (n : ℕ) (e : X' _⦋1⦌) :
    LiftsInitialHorn (φ ≫ p) n e ↔ LiftsInitialHorn p n (φ.app _ e) := by
  constructor
  · intro he σ₀ τ h₀ he₀
    obtain ⟨σ₀', h₁, h₂⟩ := exists_lift_of_rlp_mono hφ
      (SSet.yonedaEquiv.symm (hornInitialEdge.{u} n)) (SSet.yonedaEquiv.symm e) σ₀
      (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, he₀])
    obtain ⟨σ, hσ, hσp⟩ := he σ₀' τ (by rw [reassoc_of% h₂, h₀])
      (by simpa [← SSet.yonedaEquiv_comp] using congrArg SSet.yonedaEquiv h₁)
    exact ⟨σ ≫ φ, by rw [reassoc_of% hσ, h₂], by rw [Category.assoc, hσp]⟩
  · intro he σ₀ τ h₀ he₀
    obtain ⟨σ, hσ, hσp⟩ := he (σ₀ ≫ φ) τ (by rw [Category.assoc, h₀])
      (congrArg (φ.app _) he₀)
    obtain ⟨σ', h₁, h₂⟩ := exists_lift_of_rlp_mono hφ Λ[n + 2, 0].ι σ₀ σ hσ.symm
    exact ⟨σ', h₁, by rw [reassoc_of% h₂, hσp]⟩

/-- Along a trivial fibration coCartesian edges correspond. -/
theorem isCoCartesianEdge_comp_iff_of_rlp (p : X ⟶ S) (e : X' _⦋1⦌) :
    IsCoCartesianEdge (φ ≫ p) e ↔ IsCoCartesianEdge p (φ.app _ e) :=
  forall_congr' fun n => liftsInitialHorn_comp_iff_of_rlp hφ p n e

/-- The restriction of a trivial fibration to the fibres is a trivial fibration. -/
theorem rlp_fibreComp (p : X ⟶ S) (s : S _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreComp φ p s) :=
  MorphismProperty.of_isPullback
    (IsPullback.mk' (Subcomplex.fromPreimage_ι (fibre p s) φ).symm
      (fun _ _ _ h _ => (cancel_mono ((fibre p s).preimage φ).ι).1 h) fun C u v h =>
      ⟨Subcomplex.lift u (by
          rintro m _ ⟨x, rfl⟩
          change φ.app m (u.app m x) ∈ (fibre p s).obj m
          exact Set.mem_of_eq_of_mem
            (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x) (v.app m x).2),
        Subcomplex.lift_ι _ _, (cancel_mono (fibre p s).ι).1 (by
          ext m x
          exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x)⟩) hφ

end

/-- The two faces of a triangle that contain the vertex `2` have the same end. -/
theorem ι₁_whiskerLeft_δ_zero_eq (K : SSet.{u}) :
    ι₁ ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) = ι₁ ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun k => ?_
  exact Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)

variable {n : ℕ} {C C' : SSet.{u}} {φ : C' ⟶ C}
  (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) (p : C ⟶ NDelta.{u} n)
include hφ

/-- Algebras for `φ ≫ p` are the lifts of algebras for `p`. -/
theorem isDeltaAlg_comp_iff_of_rlp {O : SSet.{u}} (π : O ⟶ NDelta.{u} n) (A : O ⟶ C') :
    IsDeltaAlg π (φ ≫ p) A ↔ IsDeltaAlg π p (A ≫ φ) :=
  and_congr (by rw [Category.assoc]) (forall_congr' fun e => forall_congr' fun _ =>
    forall_congr' fun _ => isCoCartesianEdge_comp_iff_of_rlp hφ p (A.app _ e))

/-- Active pushforwards for `φ ≫ p` are the lifts of active pushforwards for `p`. -/
theorem isActivePushforward_comp_iff_of_rlp {K : SSet.{u}} (G : K ⊗ Δ[1] ⟶ C') :
    IsActivePushforward (φ ≫ p) G ↔ IsActivePushforward p (G ≫ φ) := by
  refine forall_congr' fun k => ?_
  rw [← Category.assoc (lift (const k) (𝟙 Δ[1])) G φ, SSet.yonedaEquiv_comp]
  exact and_congr (isCoCartesianEdge_comp_iff_of_rlp hφ p _) Iff.rfl

/-- Along a trivial fibration `φ`, the values of an algebra `M` for `φ ≫ p` at a morphism `ξ`
are a colimit of its values at cellular objects exactly when those of `M ≫ φ` are one. -/
theorem DeltaAlg.exists_composite_comp_iff_of_rlp (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ C') (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    (∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ C')
      (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n (φ ≫ p) : SSet.{u}))
      (x : (deltaUnderlying n (φ ≫ p) : SSet.{u}) _⦋0⦌),
      (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M ∧
        IsActivePushforward (φ ≫ p) ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
          (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying n (φ ≫ p)).ι ∧ IsColimitCocone h x) ↔
    ∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ C)
      (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u}))
      (x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌),
      (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M ≫ φ ∧
        IsActivePushforward p ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
          (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying n p).ι ∧ IsColimitCocone h x := by
  let c := fibreComp φ p (NDelta.corolla n)
  have hc := rlp_fibreComp hφ p (NDelta.corolla n)
  constructor
  · rintro ⟨G, h, x, h₁, h₂, h₀, hh⟩
    refine ⟨G ≫ φ, h ≫ c, c.app _ x, ?_, ?_, ?_,
      (isColimitCocone_comp_iff_of_trivialFibration (F := c) hc hh.1).2 hh⟩
    · rw [← Category.assoc, h₁, Category.assoc]
    · rw [← Category.assoc]
      exact (isActivePushforward_comp_iff_of_rlp hφ p _).1 h₂
    · rw [← Category.assoc, h₀, Category.assoc, Category.assoc]
      rfl
  · rintro ⟨G, h, x, h₁, h₂, h₀, hh⟩
    let K := nerve (DeltaN.ActCell ξ)ᵒᵖ
    have : Mono (K ◁ stdSimplex.δ.{u} (1 : Fin 3)) := by
      refine mono_of_mono_fac (f := K ◁ stdSimplex.σ.{u} (1 : Fin 2)) (h := 𝟙 _) ?_
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_id]
      refine congrArg (K ◁ ·) (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_)
      refine stdSimplex.ext _ _ fun j => ?_
      exact Fin.predAbove_succAbove (1 : Fin 2) _
    obtain ⟨G', hG₁, hGφ⟩ := exists_lift_of_rlp_mono hφ (K ◁ stdSimplex.δ (1 : Fin 3))
      (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) G (by rw [Category.assoc, h₁])
    let u : K ⊗ Δ[1] ⟶ C' := (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ G'
    have hu : u ≫ φ = h ≫ (deltaUnderlying n p).ι := by rw [Category.assoc, hGφ, h₀]
    let h' : K ⊗ Δ[1] ⟶ (deltaUnderlying n (φ ≫ p) : SSet.{u}) := Subcomplex.lift u
      (range_le_fibre _ _ _ (by
        rw [← Category.assoc, hu, Category.assoc, fibre_ι_comp, comp_const]))
    have hh' : h' ≫ c = h := (cancel_mono (deltaUnderlying n p).ι).1
      ((Category.assoc _ _ _).trans ((Category.assoc h' _ φ).symm.trans
        ((congrArg (· ≫ φ) (Subcomplex.lift_ι _ _)).trans hu)))
    obtain ⟨x', hx', rfl⟩ : ∃ x', ι₁ ≫ h' = const x' ∧ c.app _ x' = x := by
      by_cases hK : Nonempty (K _⦋0⦌)
      · obtain ⟨k⟩ := hK
        have e : (ι₁ ≫ h') ≫ (deltaUnderlying n (φ ≫ p)).ι =
            const (M.app _ (nerveEquiv.symm (DeltaN.ActCell.cocone ξ).pt)) := by
          rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, ι₁_whiskerLeft_δ_zero_eq,
            Category.assoc, hG₁, ι₁_nerveCocone_assoc]
          exact const_comp _ _
        refine ⟨(ι₁ ≫ h').app _ k, (cancel_mono (deltaUnderlying n (φ ≫ p)).ι).1 ?_, ?_⟩
        · rw [e, const_comp]
          refine congrArg const ?_
          exact (const_app_vertex _ k).symm.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app e _) k).symm
        · obtain ⟨hx, -⟩ := hh
          rw [← hh', ← Category.assoc] at hx
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app hx _) k).trans ?_
          exact const_app_vertex x k
      · obtain ⟨x', rfl⟩ := exists_vertex_app_eq_of_rlp hc x
        exact ⟨x', hom_ext_of_forall_isEmpty (fun m => ⟨fun s =>
          hK ⟨K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op s⟩⟩) _ _, rfl⟩
    refine ⟨G', h', x', hG₁, ?_, (Subcomplex.lift_ι _ _).symm,
      (isColimitCocone_comp_iff_of_trivialFibration (F := c) hc hx').1 (by rw [hh']; exact hh)⟩
    rw [isActivePushforward_comp_iff_of_rlp hφ p, Category.assoc, hGφ]
    exact h₂

/-- Composite algebras for `φ ≫ p` are the lifts of composite algebras for `p`, when both maps
have the tensor products, with good relative tensor products, that such algebras ask for. -/
theorem DeltaAlg.isComposite_comp_iff_of_rlp_of_structure
    (hp' : IsDeltaMonoidal n (φ ≫ p) ∧ ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (φ ≫ p) k r → HasGoodRelativeTensorProducts r)
    (hp : IsDeltaMonoidal n p ∧ ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (I : Fin n → SimplexCategory) (M : NDelta.over.{u} I ⟶ C') :
    DeltaAlg.IsComposite (φ ≫ p) I M ↔ DeltaAlg.IsComposite p I (M ≫ φ) :=
  ⟨fun h => ⟨hp.1, hp.2, (isDeltaAlg_comp_iff_of_rlp hφ p _ M).1 h.2.2.1,
      fun ξ => (exists_composite_comp_iff_of_rlp hφ p I M ξ).1 (h.2.2.2 ξ)⟩,
    fun h => ⟨hp'.1, hp'.2, (isDeltaAlg_comp_iff_of_rlp hφ p _ M).2 h.2.2.1,
      fun ξ => (exists_composite_comp_iff_of_rlp hφ p I M ξ).2 (h.2.2.2 ξ)⟩⟩

end InfinityCat
