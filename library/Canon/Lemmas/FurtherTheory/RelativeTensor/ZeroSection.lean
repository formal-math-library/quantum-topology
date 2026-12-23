import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheory.RelativeTensor.PointTarget
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.Operators.FacePairTransport
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.Initial

/-!
# The zero section of a tensored infinity-category

Let `r : M ⟶ A` be left tensored over `p`, with an initial object that the action keeps.  The
objects of `M` all whose entries are initial are initial over `r`, and there is one over each object
of `A`.  So `r` has a section with these values; it preserves coCartesian edges and it is the
smallest object over each object of `A`, up to contractible choice.

## Main definitions and results

* `FurtherTheory.HasInitialEntries`: all entries of an object are initial.
* `FurtherTheory.isInitialOver_of_hasInitialEntries`
* `FurtherTheory.exists_zeroSection`: the section.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  FoundationalLemmas.MonoidalTensor InfinityCat

namespace FurtherTheory

/-- A value naturally equivalent to an initial one is initial. -/
theorem isStronglyInitial_app_of_areNaturallyEquivalent {K X : SSet.{u}} [Quasicategory X]
    {f g : K ⟶ X} (h : AreNaturallyEquivalent f g) {k : K _⦋0⦌}
    (hk : IsStronglyInitial (f.app _ k)) : IsStronglyInitial (g.app _ k) := by
  obtain ⟨e, he⟩ := h.exists_edge k
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact hk.of_invStruct I

/-- If `(ρ, F)` is an equivalence onto a product, then a vertex is initial over `ρ` as soon as its
image under `F` is initial. -/
theorem isInitialOver_of_isEquivalence_lift {S T U : SSet.{u}} {ρ : S ⟶ T} {F : S ⟶ U}
    [InnerFibration ρ] [Quasicategory T] (h : InfinityCat.IsEquivalence (lift ρ F)) {z : S _⦋0⦌}
    (hz : IsStronglyInitial (F.app _ z)) : IsInitialOver ρ z := by
  intro n σ τ hστ hσ
  obtain ⟨w, hw⟩ := hz n (σ ≫ F) (congrArg (F.app _) hσ)
  refine h.exists_lift_over (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) (fun b => ?_) σ τ w
    hστ hw.symm
  rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
  exact Set.mem_univ _

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- An object of a tensored infinity-category *has initial entries* if every coCartesian edge from
it to an underlying object ends at an initial one. -/
def HasInitialEntries (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (z : M _⦋0⦌) : Prop :=
  ∀ (x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) (e : Edge z x.1),
    IsCoCartesianEdge (r ≫ p) e.edge → IsStronglyInitial x

/-- Transport keeps objects with initial entries. -/
theorem HasInitialEntries.of_isCoCartesianEdge [Quasicategory M] (hp : InnerFibration (r ≫ p))
    {z z' : M _⦋0⦌} (hz : HasInitialEntries p r z) (e : Edge z z')
    (he : IsCoCartesianEdge (r ≫ p) e.edge) : HasInitialEntries p r z' := fun x e' he' => by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨c, ⟨s⟩⟩ := exists_compStruct e e'
  have h := IsCoCartesianEdge.long_of_triangle hp s.simplex (by rw [s.d₂]; exact he)
    (by rw [s.d₀]; exact he')
  exact hz x c (s.d₁ ▸ h)

/-- An underlying object with initial entries is initial. -/
theorem HasInitialEntries.isStronglyInitial [Quasicategory M] (hp : InnerFibration (r ≫ p))
    {x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} (hx : HasInitialEntries p r x.1) :
    IsStronglyInitial x := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  exact hx x (Edge.id x.1) (isCoCartesianEdge_σ_zero' hp x.1)

/-- Every vertex of `N(Δᵒᵖ)` is some `[m]`. -/
theorem exists_eq_pt_len (s : (NDelta.{u} 1) _⦋0⦌) : ∃ m : ℕ, s = NDelta.pt fun _ => ⦋m⦌ :=
  ⟨((nerveEquiv s).unop.shape 0).len, (nerveEquiv.symm_apply_apply s).symm.trans
    (congrArg (fun I => NDelta.pt.{u} I)
      (funext fun j => by rw [Subsingleton.elim j 0]; rfl))⟩

/-- An object with initial entries is initial over `r` within its fibre. -/
theorem isFibrewiseInitialOver_of_hasInitialEntries (hr : IsLeftTensored p r) {z : M _⦋0⦌}
    (hz : HasInitialEntries p r z) : IsFibrewiseInitialOver r p z := by
  have := hr.isCoCartesianFibration.1
  have := hr.isDeltaMonoidal.isCoCartesianFibration.1
  have := hr.innerFibration
  intro n σ τ hστ hσ hτ
  obtain ⟨m, hm⟩ := exists_eq_pt_len (p.app _ (r.app _ z))
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋m⦌
  obtain ⟨F, hF, hE⟩ := hr.segal m
  let z' : (fibre (r ≫ p) s : SSet.{u}) _⦋0⦌ := ⟨z, (vertex_mem_fibre_iff _ _ _).2 hm⟩
  obtain ⟨e, he₁, he₀, -, hec⟩ := hF.exists_isCoCartesianEdge z'
  have := innerFibration_fibreMap p r s
  have : Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p s
  have hτ' : τ ≫ p = SSet.const s := hτ.trans (congrArg SSet.const hm)
  have hσ' : σ ≫ r ≫ p = SSet.const s := by
    rw [← Category.assoc, hστ, Category.assoc, hτ', comp_const]
  obtain ⟨l, hl, hlτ⟩ := isInitialOver_of_isEquivalence_lift hE
    (hz (F.app _ z') (Edge.mk e he₁ he₀) hec) n
    (Subcomplex.lift σ (range_le_fibre _ _ _ hσ')) (Subcomplex.lift τ (range_le_fibre _ _ _ hτ'))
    ((cancel_mono (fibre p s).ι).1 hστ) (Subtype.ext hσ)
  exact ⟨l ≫ (fibre (r ≫ p) s).ι, congrArg (· ≫ (fibre (r ≫ p) s).ι) hl,
    congrArg (· ≫ (fibre p s).ι) hlτ⟩

/-- **An object with initial entries is initial over `r`.** -/
theorem isInitialOver_of_hasInitialEntries (hr : IsLeftTensored p r) {z : M _⦋0⦌}
    (hz : HasInitialEntries p r z) : IsInitialOver r z := by
  have := hr.innerFibration
  have := hr.quasicategory_base
  have := hr.isIsofibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  exact isInitialOver_of_isFibrewiseInitialOver hr.isCoCartesianFibration.hasForwardTransport
    hr.isDeltaMonoidal.isCoCartesianFibration.hasForwardTransport
    (fun w => isCoCartesianEdge_σ_zero' hr.isCoCartesianFibration.1 w) hr.isCoCartesianEdge_map
    fun z' e he => isFibrewiseInitialOver_of_hasInitialEntries hr
      (hz.of_isCoCartesianEdge hr.isCoCartesianFibration.1 e he)

section Existence

variable {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
  (tensoredUnderlying p r : SSet.{u})}

/-- If the last entry of an object is initial and the action keeps initial objects, then all its
entries are initial. -/
theorem hasInitialEntries_of_last (hr : IsLeftTensored p r) (hT : IsActionFunctor p r T)
    (hTi : ∀ a x, IsStronglyInitial x → IsStronglyInitial (T.app _ (a, x))) {m : ℕ}
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m) F)
    (z : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) _⦋0⦌)
    (hz : IsStronglyInitial (F.app _ z)) : HasInitialEntries p r z.1 := by
  intro x e he
  have hq := hr.isCoCartesianFibration
  have := hq.1
  have := hr.isIsofibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  obtain ⟨F₁, D, hF₁, hD, hDT⟩ := hT
  -- the vertex under the edge
  let g : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋m⦌) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) :=
    (e.map (r ≫ p)).ofEq ((vertex_mem_fibre_iff _ _ _).1 z.2) ((vertex_mem_fibre_iff _ _ _).1 x.2)
  obtain ⟨φ, hφ⟩ : ∃ φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌, g = NDelta.edgeOf φ :=
    ⟨(nerve.homEquiv g).unop 0, nerve.homEquiv.injective (by
      refine Eq.trans ?_ (nerve.homEquiv.apply_symm_apply _).symm
      refine Quiver.Hom.unop_inj (funext fun j => ?_)
      rw [Subsingleton.elim j 0]
      rfl)⟩
  let ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
    SimplexCategory.mkOfLe (φ.toOrderHom 0) (Fin.last m) (Fin.le_last _)
  obtain ⟨P, hP⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (NDelta.edgeOf.{u} ψ)
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (NDelta.edgeOf.{u} φ)
  have h₁ : AreNaturallyEquivalent (P ≫ F₁) F :=
    areNaturallyEquivalent_edgeOf_comp hq hP hF₁ (by ext i : 3; fin_cases i; rfl) hF
  have h₀ : AreNaturallyEquivalent (P ≫ D) G :=
    areNaturallyEquivalent_edgeOf_comp hq hP hD (by ext i : 3; fin_cases i; rfl) hG
  have hGz : IsStronglyInitial (G.app _ z) := isStronglyInitial_app_of_areNaturallyEquivalent h₀
    (isStronglyInitial_app_of_areNaturallyEquivalent hDT.symm (hTi _ _
      (isStronglyInitial_app_of_areNaturallyEquivalent h₁.symm hz)))
  obtain ⟨e', he'₁, he'₀, he'p, he'c⟩ := hG.exists_isCoCartesianEdge z
  obtain ⟨s, hs, -⟩ := IsCoCartesianEdge.exists_fibre_comparison hq (e := Edge.mk e' he'₁ he'₀)
    he'c he (he'p.trans (congrArg Edge.edge hφ).symm)
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk
    (E := (tensoredUnderlying p r : SSet.{u})) s hs
  exact hGz.of_invStruct I

/-- Over each object of the base there is one with initial entries. -/
theorem exists_hasInitialEntries (hr : IsLeftTensored p r) (hT : IsActionFunctor p r T)
    (hTi : ∀ a x, IsStronglyInitial x → IsStronglyInitial (T.app _ (a, x)))
    {o : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} (ho : IsStronglyInitial o) (a : A _⦋0⦌) :
    ∃ z, r.app _ z = a ∧ HasInitialEntries p r z := by
  have := hr.isCoCartesianFibration.1
  have := hr.isDeltaMonoidal.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  obtain ⟨m, hm⟩ := exists_eq_pt_len (p.app _ a)
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋m⦌
  let t : (fibre p s : SSet.{u}) _⦋0⦌ := ⟨a, (vertex_mem_fibre_iff _ _ _).2 hm⟩
  obtain ⟨F, hF, hE⟩ := hr.segal m
  obtain ⟨-, -, G, -, hG⟩ := hE
  obtain ⟨ε, hε⟩ := hG.exists_edge (t, o)
  let y := G.app _ (t, o)
  have : Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p s
  obtain ⟨I⟩ := (hε.map (snd _ _)).nonempty_invStruct
  obtain ⟨-, -, -, hlift⟩ := isIsofibration_fibreMap p r hr.isIsofibration s
  obtain ⟨z, k, ⟨K⟩, hk⟩ := hlift y t (ε.map (fst _ _)) (hε.map (fst _ _)).nonempty_invStruct
  have hz : (fibreMap r rfl s).app _ z = t := by
    rw [← k.tgt_eq, δ_naturality_apply, hk]
    exact (ε.map (fst _ _)).tgt_eq
  exact ⟨z.1, congrArg Subtype.val hz, hasInitialEntries_of_last hr hT hTi hF z
    ((ho.of_invStruct ⟨_, I.invHomId, I.homInvId⟩).of_invStruct (K.map F))⟩

end Existence

/-- Over each object of the base of a presentably tensored infinity-category there is one with
initial entries. -/
theorem exists_hasInitialEntries_of_isPresentablyLeftTensored
    (hr : IsPresentablyLeftTensored.{w} p r) (a : A _⦋0⦌) :
    ∃ z, r.app _ z = a ∧ HasInitialEntries p r z := by
  obtain ⟨hl, ⟨_, hU⟩, hc⟩ := hr
  obtain ⟨T, hT⟩ := exists_isActionFunctor_of_isLeftTensored hl
  obtain ⟨o, ho⟩ := exists_isHomInitial_of_hasSmallColimits hU.1
  refine exists_hasInitialEntries hl hT (fun b x hx => ?_) (isStronglyInitial_of_isHomInitial ho) a
  have h := isStronglyInitial_of_isHomInitial
    (isHomInitial_app_of_preservesSmallColimits ((hc T hT).2 b) hx.isHomInitial)
  exact (congrArg (fun y => IsStronglyInitial (T.app _ (y, x))) (SSet.const_app_vertex b x)).mp h

/-- **The zero section.**  If over each object of the base there is one with initial entries, then
these are the values of a section that preserves coCartesian edges, with a transformation over the
base from the zero object at the base point to each object. -/
theorem exists_zeroSection (hr : IsLeftTensored p r)
    (h : ∀ a, ∃ z, r.app _ z = a ∧ HasInitialEntries p r z) :
    ∃ (s : A ⟶ M) (η : M ⊗ Δ[1] ⟶ M), s ≫ r = 𝟙 A ∧ ι₀ ≫ η = r ≫ s ∧ ι₁ ≫ η = 𝟙 M ∧
      η ≫ r = fst _ _ ≫ r ∧
      (∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge (r ≫ p) (s.app _ e)) ∧
      ∀ a, HasInitialEntries p r (s.app _ a) := by
  have := hr.isIsofibration.1
  have := hr.quasicategory_base
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hq := hr.isCoCartesianFibration.1
  choose m hmr hm using h
  obtain ⟨s, hs, hsm⟩ := IsInitialOver.exists_section m hmr fun a =>
    isInitialOver_of_hasInitialEntries hr (hm a)
  have hse : ∀ a, HasInitialEntries p r (s.app _ a) := fun a => (hsm a).symm ▸ hm a
  have hsi := fun a => isInitialOver_of_hasInitialEntries hr (hse a)
  obtain ⟨Φ, hΦ, hΦr⟩ := exists_cylinder_of_isInitialOver (π := r) ![r ≫ s, 𝟙 M] (snd _ _ ≫ r)
    (fun ε => by
      rw [lift_snd_assoc, Category.id_comp]
      fin_cases ε
      · exact (by rw [Category.assoc, hs, Category.comp_id] : r = (r ≫ s) ≫ r)
      · exact (Category.id_comp r).symm)
    fun k => hsi (r.app _ k)
  refine ⟨s, (β_ M Δ[1]).hom ≫ Φ, hs, ?_, ?_, ?_, fun e he => ?_, hse⟩
  · exact (Category.assoc _ _ _).symm.trans (hΦ 0)
  · exact (Category.assoc _ _ _).symm.trans (hΦ 1)
  · rw [Category.assoc, hΦr, braiding_hom_snd_assoc]
  · obtain ⟨d, hd, hdr, -, hdc⟩ := hr.exists_isCoCartesianEdge_lift (s.app _ (A.δ 1 e)) e
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) (A.δ 1 e) :).symm he
    exact IsInitialOver.isCoCartesianEdge_app_of_lift (r := 𝟙 M) hq hs hsi e d hd hdr hdc
      (isInitialOver_of_hasInitialEntries hr
        ((hse _).of_isCoCartesianEdge hq (Edge.mk d hd rfl) hdc))

end FurtherTheory
