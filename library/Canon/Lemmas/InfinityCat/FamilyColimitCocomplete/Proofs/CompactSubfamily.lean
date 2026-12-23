import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.FamilyColimitCocomplete.Proofs.CompactPresentation
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace
import Canon.Lemmas.InfinityCat.SmallModelOfRetracts

/-!
# Compact generators of a family of presentable infinity-categories

Let `p : R ⟶ K` be a coCartesian fibration over a small base whose fibres are presentable and whose
transport functors preserve small colimits.  For a suitable regular cardinal `κ` the objects all of
whose pushforwards are `κ`-compact form a subfamily: it is kept by pushforward, has small models,
and generates every fibre under small `κ`-filtered colimits.  So its fibres present those of `p`.

See more: Lurie, *Higher topos theory*, Propositions 5.4.2.11 and 5.4.7.7 and Theorem 5.5.1.1.

## Main definitions and results

* `InfinityCat.compactSubfamily κ p`: the objects with `κ`-compact pushforwards.
* `InfinityCat.exists_generators_compactSubfamily`: they generate the fibres.
* `InfinityCat.exists_small_models_compactSubfamily`: small models.
* `InfinityCat.exists_presented_subfamily`: a small subfamily that presents the fibres.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

namespace InfinityCat

variable {R K : SSet.{u}} {p : R ⟶ K} {κ : Cardinal.{w}}

/-- A compact object that is a filtered colimit of objects in a set is a retract of one of them. -/
theorem exists_retract_of_isColimitCocone {C Z : SSet.{u}} [Quasicategory C]
    (hκ : Cardinal.aleph0 ≤ κ) {S : Set (C _⦋0⦌)} {x : C _⦋0⦌} (hx : SSet.IsCardinalCompact.{w} κ x)
    (hZ : ∀ n, Small.{w} (Z.obj n)) (hf : SSet.IsCardinalFiltered.{w} κ Z) {h : Z ⊗ Δ[1] ⟶ C}
    (hh : IsColimitCocone h x) (hS : ∀ k : Z _⦋0⦌, (ι₀ ≫ h).app _ k ∈ S) :
    ∃ s ∈ S, Nonempty (Retract (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x)
      (Truncated.HomotopyCategory.mk s)) := by
  obtain ⟨q, hq⟩ : ∃ q, ι₀ ≫ h = q := ⟨_, rfl⟩
  obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq (p := q) h x hq hh.1
  obtain ⟨k₀⟩ := IsCardinalFiltered.nonempty_vertex hκ hf
  rw [← hc] at hh
  obtain ⟨k, α, hα⟩ := hx.exists_coconeLeg_factor hf hh.sset k₀ (𝟙 _)
  exact ⟨q.app _ k, hq ▸ hS k, ⟨⟨α, edgeClass (coconeLeg c k), hα⟩⟩⟩

/-- The objects of a family all of whose pushforwards are `κ`-compact in their fibres. -/
def compactSubfamily (κ : Cardinal.{w}) (p : R ⟶ K) : Set (R _⦋0⦌) :=
  {z | ∀ e : R _⦋1⦌, IsCoCartesianEdge p e → R.δ 1 e = z →
    ∀ (t : K _⦋0⦌) (y : (fibre p t : SSet.{u}) _⦋0⦌), R.δ 0 e = y.1 →
      SSet.IsCardinalCompact.{w} κ y}

/-- These objects are `κ`-compact in their fibres. -/
theorem isCardinalCompact_of_mem_compactSubfamily [Quasicategory K] (hp : InnerFibration p)
    {t : K _⦋0⦌} {y : (fibre p t : SSet.{u}) _⦋0⦌} (hy : y.1 ∈ compactSubfamily κ p) :
    SSet.IsCardinalCompact.{w} κ y :=
  hy _ (isCoCartesianEdge_σ hp y.1) (δ_comp_σ_succ_apply (i := 0) y.1) t y
    (δ_comp_σ_self_apply (i := 0) y.1)

/-- These objects are kept by pushforward. -/
theorem isPushforwardClosed_compactSubfamily [Quasicategory K] (hp : IsCoCartesianFibration p) :
    IsPushforwardClosed p (compactSubfamily κ p) := by
  intro e he hz e' he' h t y hy
  have := hp.1
  have := quasicategory_of_innerFibration p
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (Edge.mk' e).toTruncated ≫
      Truncated.HomotopyCategory.homMk ((Edge.mk' e').ofEq h rfl).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (Edge.mk' e) ((Edge.mk' e').ofEq h rfl) a).2
    ha.symm
  have hs : IsCoCartesianEdge p a.edge := by
    have := IsCoCartesianEdge.long_of_triangle hp.1 s.simplex (s.d₂.symm ▸ he) (s.d₀.symm ▸ he')
    exact s.d₁ ▸ this
  exact hz _ hs a.src_eq t y (a.tgt_eq.trans hy)

/-- A transport functor carries these objects to compact ones. -/
theorem isCardinalCompact_app_of_mem_compactSubfamily {s t : K _⦋0⦌} {f : Edge s t}
    {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    {x : (fibre p s : SSet.{u}) _⦋0⦌} (hx : x.1 ∈ compactSubfamily κ p) :
    SSet.IsCardinalCompact.{w} κ (F.app _ x) := by
  obtain ⟨k, ⟨-, hc⟩, hk₀, hk₁⟩ := hF
  exact hx _ (hc x)
    ((δ_one_component k x).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hk₀ _) x)) t _
    ((δ_zero_component k x).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hk₁ _) x))

/-- An object belongs to the subfamily as soon as one transport functor over every edge carries it
to a compact object. -/
theorem mem_compactSubfamily_of_forall_edge [Quasicategory K] (hp : IsCoCartesianFibration p)
    {s : K _⦋0⦌} {x : (fibre p s : SSet.{u}) _⦋0⦌}
    (h : ∀ (t : K _⦋0⦌) (f : Edge s t), ∃ F, IsAssociatedFunctor p f F ∧
      SSet.IsCardinalCompact.{w} κ (F.app _ x)) : x.1 ∈ compactSubfamily κ p := by
  intro e he hz t y hy
  have := hp.1
  have := quasicategory_fibre p t
  have hv : ∀ {r : K _⦋0⦌} (v : (fibre p r : SSet.{u}) _⦋0⦌), p.app _ v.1 = r := fun {r} v =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp p r) _) v).trans
      (const_app_vertex _ _)
  obtain ⟨F, hF, hc⟩ := h t ((Edge.mk' (p.app _ e)).ofEq
    ((δ_naturality_apply p 1 e).symm.trans (hz ▸ hv x))
    ((δ_naturality_apply p 0 e).symm.trans (hy ▸ hv y)))
  exact isCardinalCompact_of_vertexIso
    ((IsAssociatedFunctor.nonempty_hoObj_iso hp hF x he rfl hz hy).map Iso.symm) hc

section Transport

variable [Quasicategory K] (hp : IsCoCartesianFibration p)
  (hF : ∀ (s t : K _⦋0⦌) (f : Edge s t) (F : (fibre p s : SSet.{u}) ⟶ fibre p t),
    IsAssociatedFunctor p f F → SSet.PreservesSmallColimits.{w} F)

include hp hF

/-- The objects of the subfamily in a fibre are closed under colimits of diagrams with fewer than
`κ` cells. -/
theorem mem_compactSubfamily_of_isColimitCocone (hκ : κ.IsRegular) {s : K _⦋0⦌} {N : SSet.{u}}
    (hN : HasCardinalLT (Σ n, N.nonDegenerate n) κ) {h : N ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})}
    {x : (fibre p s : SSet.{u}) _⦋0⦌} (hh : IsColimitCocone h x)
    (hk : ∀ k, ((ι₀ ≫ h).app _ k).1 ∈ compactSubfamily κ p) : x.1 ∈ compactSubfamily κ p := by
  have := hp.1
  refine mem_compactSubfamily_of_forall_edge hp fun t f => ?_
  have := quasicategory_fibre p t
  obtain ⟨F, hf⟩ := hp.exists_isAssociatedFunctor f
  exact ⟨F, hf, IsColimitCocone.isCardinalCompact hκ hN
    ((preservesSmallColimits_iff F).1 (hF s t f F hf) N (small_obj_of_hasCardinalLT hN) h x hh)
    fun k => isCardinalCompact_app_of_mem_compactSubfamily hf (hk k)⟩

/-- **Compact generators of a family.**  For some regular `κ` every object of every fibre is a small
`κ`-filtered colimit of objects of a small set in the subfamily. -/
theorem exists_generators_compactSubfamily (hK : ∀ d, Small.{w} (K.obj d))
    (hfib : ∀ s, ∃ _ : Quasicategory (fibre p s : SSet.{u}),
      IsPresentable.{w} (fibre p s : SSet.{u})) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ s, ∃ S : Set ((fibre p s : SSet.{u}) _⦋0⦌),
      Small.{w} S ∧ (∀ x ∈ S, x.1 ∈ compactSubfamily κ p) ∧
      ∀ x : (fibre p s : SSet.{u}) _⦋0⦌, ∃ (Z : SSet.{u}) (_ : ∀ n, Small.{w} (Z.obj n))
        (h : Z ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})), SSet.IsCardinalFiltered.{w} κ Z ∧
          IsColimitCocone h x ∧ ∀ k : Z _⦋0⦌, (ι₀ ≫ h).app _ k ∈ S := by
  choose hq hpr using hfib
  choose κ₁ G hκ₁ hG hGc hGd using fun s => IsPresentable.exists_detecting (hpr s).sset
  choose F hFa using fun (s t : K _⦋0⦌) (f : Edge s t) => hp.exists_isAssociatedFunctor f
  have hE : ∀ s t : K _⦋0⦌, Small.{w} (Edge s t) := fun s t =>
    have := hK (op ⦋1⦌)
    small_of_injective (f := fun e : Edge s t => e.edge) fun a b h => Edge.ext h
  have hK₀ := hK (op ⦋0⦌)
  choose κ₂ hκ₂ _ hc₂ using fun t => exists_cardinal_isCardinalCompact (hpr t).sset
    (fun i : Σ s, Edge s t × G s => (F i.1 t i.2.1).app _ i.2.2.1) 0
  obtain ⟨κ, hκ, hlt⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    fun t : K _⦋0⦌ => (κ₂ t).out
  have hle : ∀ t, κ₂ t ≤ κ := fun t => by
    have := (hasCardinalLT_iff_cardinal_mk_lt _ _).1 (hlt t)
    rw [Cardinal.mk_out] at this
    exact this.le
  refine ⟨κ, hκ, fun s => ?_⟩
  have := hG s
  have hfill := hasSmallFillers_of_locallySmall (hpr s).2.1
  have hcol : ∀ Z : SSet.{u}, (∀ d, Small.{w} (Z.obj d)) →
      HasColimitsOfShape Z (fibre p s : SSet.{u}) := fun Z hZ =>
    hasColimitsOfShape_of_isCocomplete (hpr s).1 hZ
  obtain ⟨S, hS, hGS, hSP, hclosed⟩ := exists_small_colimitClosed hκ hfill hcol
    {x | x.1 ∈ compactSubfamily κ p}
    (fun N hN h x hh hk => mem_compactSubfamily_of_isColimitCocone hp hF hκ hN hh hk) (G s)
    fun x hx => mem_compactSubfamily_of_forall_edge hp fun t f =>
      ⟨F s t f, hFa s t f, isCardinalCompact_of_le (hle t) (hc₂ t ⟨s, f, x, hx⟩)⟩
  have := hp.1
  exact ⟨S, hS, hSP, exists_isColimitCocone_of_detecting hκ hfill hcol S
    (fun x hx => isCardinalCompact_of_mem_compactSubfamily hp.1 (hSP hx)) hclosed
    fun a b e he => hGd s e fun g hg => he g (hGS hg)⟩

omit hF in
/-- **Small models of the subfamily**, in total and fibre by fibre. -/
theorem exists_small_models_compactSubfamily (hK : ∀ d, Small.{w} (K.obj d))
    (hfill : ∀ s, HasSmallFillers.{w} (fibre p s : SSet.{u})) (hκ : κ.IsRegular)
    (hgen : ∀ s, ∃ S : Set ((fibre p s : SSet.{u}) _⦋0⦌), Small.{w} S ∧
      ∀ x : (fibre p s : SSet.{u}) _⦋0⦌, ∃ (Z : SSet.{u}) (_ : ∀ n, Small.{w} (Z.obj n))
        (h : Z ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})), SSet.IsCardinalFiltered.{w} κ Z ∧
          IsColimitCocone h x ∧ ∀ k : Z _⦋0⦌, (ι₀ ≫ h).app _ k ∈ S) :
    (∃ (A : SSet.{u}) (_ : ∀ n, Small.{w} (A.obj n))
      (φ : A ⟶ (fullSubcomplex R (compactSubfamily κ p) : SSet.{u})), IsEquivalence φ) ∧
    ∀ s, ∃ (A : SSet.{u}) (_ : ∀ n, Small.{w} (A.obj n))
      (φ : A ⟶ (fibre ((fullSubcomplex R (compactSubfamily κ p)).ι ≫ p) s : SSet.{u})),
        IsEquivalence φ := by
  have := hp.1
  have := quasicategory_of_innerFibration p
  choose S hS hgen using hgen
  have key : ∀ s (x : (fibre p s : SSet.{u}) _⦋0⦌), x.1 ∈ compactSubfamily κ p →
      ∃ y ∈ S s, Nonempty (Retract (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (fibre p s : SSet.{u})) x) (Truncated.HomotopyCategory.mk y)) := by
    intro s x hx
    obtain ⟨Z, hZ, h, hf, hh, hk⟩ := hgen s x
    exact exists_retract_of_isColimitCocone hκ.aleph0_le
      (isCardinalCompact_of_mem_compactSubfamily hp.1 hx) hZ hf hh hk
  constructor
  · have hK₀ := hK (op ⦋0⦌)
    refine (hp.hasSmallFillers hK hfill).exists_isEquivalence_of_retract
      (Set.range fun i : Σ s, S s => i.2.1.1) fun x hx => ?_
    let x' : (fibre p (p.app _ x) : SSet.{u}) _⦋0⦌ := ⟨x, mem_fibre_of_app_eq (𝟙 _) (by simp)⟩
    obtain ⟨y, hy, ⟨r⟩⟩ := key _ x' hx
    exact ⟨y.1, ⟨⟨_, y, hy⟩, rfl⟩, ⟨r.map (Truncated.mapHomotopyCategory
      ((truncation 2).map (fibre p (p.app _ x)).ι))⟩⟩
  · intro s
    have := quasicategory_fibre p s
    have := hS s
    obtain ⟨A, hA, φ, hφ⟩ := (hfill s).exists_isEquivalence_of_retract
      (P := {x | x.1 ∈ compactSubfamily κ p}) (S s) (key s)
    obtain ⟨θ, _, -⟩ := exists_isIso_fibre_fullSubfamily p (compactSubfamily κ p) s
    have := hφ.2.1
    exact ⟨A, hA, φ ≫ inv θ, hφ.comp (isEquivalence_of_isIso (inv θ))⟩

end Transport

/-- **A presented subfamily.**  A family of presentable infinity-categories over a small base with
colimit preserving transport has a subfamily, kept by pushforward and with small models, whose
fibres present those of the family. -/
theorem exists_presented_subfamily {R K : SSet.{w + 1}} [Quasicategory K] {p : R ⟶ K}
    (hp : IsCoCartesianFibration p) (hK : ∀ d, Small.{w} (K.obj d))
    (hfib : ∀ s, ∃ _ : Quasicategory (fibre p s : SSet.{w + 1}),
      IsPresentable.{w} (fibre p s : SSet.{w + 1}))
    (hF : ∀ (s t : K _⦋0⦌) (f : Edge s t) (F : (fibre p s : SSet.{w + 1}) ⟶ fibre p t),
      IsAssociatedFunctor p f F → SSet.PreservesSmallColimits.{w} F) :
    ∃ P : Set (R _⦋0⦌), IsPushforwardClosed p P ∧
      (∃ (A : SSet.{w + 1}) (_ : ∀ n, Small.{w} (A.obj n))
        (φ : A ⟶ (fullSubcomplex R P : SSet.{w + 1})), IsEquivalence φ) ∧
      ∀ s, ∃ (D Q : SSet.{w + 1}) (_ : ∀ n, Small.{w} (D.obj n)) (_ : Quasicategory Q)
        (φ : D ⟶ (fibre ((fullSubcomplex R P).ι ≫ p) s : SSet.{w + 1})) (y : D ⟶ Q)
        (W : Set (Q _⦋1⦌)), IsEquivalence φ ∧ Small.{w} W ∧
          IsPresentedBy.{w} (φ ≫ fibreMap (fullSubcomplex R P).ι rfl s) y (· ∈ W) := by
  have := hp.1
  obtain ⟨κ, hκ, hgen⟩ := exists_generators_compactSubfamily hp hF hK hfib
  choose hq hpr using hfib
  choose S hS hSP hgen using hgen
  obtain ⟨hA, hD⟩ := exists_small_models_compactSubfamily hp hK
    (fun s => hasSmallFillers_of_locallySmall (hpr s).2.1) hκ fun s => ⟨S s, hS s, hgen s⟩
  refine ⟨compactSubfamily κ p, isPushforwardClosed_compactSubfamily hp, hA, fun s => ?_⟩
  let P := compactSubfamily κ p
  obtain ⟨D, hDs, φ, hφ⟩ := hD s
  have := hφ.1
  obtain ⟨θ, _, hθ⟩ := exists_isIso_fibre_fullSubfamily p P s
  have hi : fibreMap (fullSubcomplex R P).ι rfl s = θ ≫ (fullSubcomplex _ _).ι := by
    rw [← cancel_mono (fibre p s).ι, Category.assoc, hθ]
    exact Subcomplex.lift_ι _ _
  have := hφ.2.1
  have := quasicategory_of_iso (asIso θ)
  have hff : IsFullyFaithful (φ ≫ fibreMap (fullSubcomplex R P).ι rfl s) := by
    rw [hi, ← Category.assoc]
    exact isFullyFaithful_comp_of_quasicategory
      (hφ.comp (isEquivalence_of_isIso θ)).isFullyFaithful_mapSpace
      (isFullyFaithful_fullSubcomplex_ι _)
  obtain ⟨Q, hQ, y, W, hW, h⟩ := exists_isPresentedBy_of_generators (hpr s) hκ hff
    (fun d => isCardinalCompact_of_mem_compactSubfamily hp.1
      ((vertex_mem_fullSubcomplex_iff _).1 (φ.app _ d).1.2)) fun x => by
      obtain ⟨Z, hZ, h, hf, hh, hk⟩ := hgen s x
      refine ⟨Z, h, ⟨hZ, hf⟩, hh, fun k => ?_⟩
      obtain ⟨ψ, -, e⟩ := hφ.2.2
      let v : (fullSubcomplex (fibre p s : SSet.{w + 1}) {x | x.1 ∈ P} : SSet.{w + 1}) _⦋0⦌ :=
        ⟨(ι₀ ≫ h).app _ k, (vertex_mem_fullSubcomplex_iff _).2 (hSP s _ (hk k))⟩
      have hv := nonempty_hoIso_map (fibreMap (fullSubcomplex R P).ι rfl s)
        (vertexIso_app_of_areNaturallyEquivalent e ((inv θ).app _ v))
      have hv₀ : (fibreMap (fullSubcomplex R P).ι rfl s).app _ ((inv θ).app _ v) =
          (ι₀ ≫ h).app _ k := by
        rw [hi]
        exact congrArg Subtype.val
          (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id θ) _) v)
      exact ⟨ψ.app _ ((inv θ).app _ v), hv₀ ▸ hv⟩
  exact ⟨D, Q, hDs, hQ, φ, y, W, hφ, hW, h⟩

end InfinityCat
