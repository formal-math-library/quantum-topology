import Canon.Lemmas.InfinityCat.TruthValuesSplit
import Canon.Lemmas.InfinityCat.TruthValuesDelta
import Canon.Lemmas.InfinityCat.TruthValuesFibreColimit

/-!
# Families of truth values over a split functor as monoidal infinity-categories

Let a functor from the opposite of `Δⁿ` to pointed finite sets split into `k` copies of the cut
functor.  The pullback of the truth values along its nerve is then an infinity-category with `n`
compatible tensor products, and its underlying monoidal infinity-categories have good relative
tensor products: their objects are the `k`-tuples of truth values, with componentwise
disjunction as tensor product, so that every colimit is a componentwise disjunction.

The proofs only use that the points over an object `I` are the pairs of a cell of `I` and a
point over the corolla, each cell morphism keeping the points of its cell.

## Main results

* `InfinityCat.PropFam.Split.isDeltaMonoidal`
* `InfinityCat.PropFam.Split.hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.PropFam

/-! ### Pushforwards that split a family into blocks -/

/-- Let the points of `⟨N⟩` be the pairs of an element of `ι` and a point of `⟨M⟩`, and let
`α i` send the pairs with first entry `i` to their second entry and all other points to the
base point.  Then the pushforwards along the `α i` identify the families of `N` propositions
with the `ι`-tuples of families of `M` propositions. -/
theorem isIso_pi_lift_nerveMap_pushFunctor_of_prod {ι : Type} {N M : ℕ}
    (e : ι × Fin M ≃ Fin N) (α : ι → Fin N → Option (Fin M))
    (hα : ∀ i a b, α i a = some b ↔ a = e (i, b))
    [HasProduct fun _ : ι => nerve (Fibre.{w} M)] :
    IsIso (Pi.lift fun i : ι => nerveMap (pushFunctor.{w} (α i))) := by
  have hpush : ∀ (q : Fin N → Prop) (i : ι) (b : Fin M), push (α i) q b ↔ q (e (i, b)) :=
    fun q i b => ⟨fun ⟨a, ha, hq⟩ => (hα i a b).1 ha ▸ hq,
      fun hq => ⟨_, (hα i _ b).2 rfl, hq⟩⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  refine (isIso_iff_bijective _).2 ?_
  have hπ : ∀ (i : ι) (σ : (nerve (Fibre.{w} N)).obj Δ),
      (Pi.π (fun _ : ι => nerve (Fibre.{w} M)) i).app Δ
        ((Pi.lift fun i : ι => nerveMap (pushFunctor.{w} (α i))).app Δ σ) =
        σ ⋙ pushFunctor (α i) := fun i σ =>
    congrArg (fun φ => φ.app Δ σ)
      (Pi.lift_π (fun i : ι => nerveMap (pushFunctor.{w} (α i))) i)
  constructor
  · intro σ τ h
    have h' : ∀ i, σ ⋙ pushFunctor (α i) = τ ⋙ pushFunctor (α i) :=
      fun i => by rw [← hπ, ← hπ, h]
    refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j f => Subsingleton.elim _ _)
    ext a
    obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective a
    have := congrArg (fun q : Fibre.{w} M => q.mem b) (Functor.congr_obj (h' i) j)
    exact (hpush _ i b).symm.trans ((iff_of_eq this).trans (hpush _ i b))
  · intro z
    let zc : ι → ComposableArrows (Fibre.{w} M) Δ.unop.len := fun i =>
      (Pi.π (fun _ : ι => nerve (Fibre.{w} M)) i).app Δ z
    let σ : ComposableArrows (Fibre.{w} N) Δ.unop.len :=
      { obj := fun j => ⟨fun a => ((zc (e.symm a).1).obj j).mem (e.symm a).2⟩
        map := fun f => ⟨fun a h => ((zc (e.symm a).1).map f).down (e.symm a).2 h⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨σ, pi_obj_ext _ _ _ fun i => (hπ i σ).trans ?_⟩
    refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j f => Subsingleton.elim _ _)
    ext b
    refine (hpush _ i b).trans ?_
    change ((zc (e.symm (e (i, b))).1).obj j).mem (e.symm (e (i, b))).2 ↔ _
    rw [e.symm_apply_apply]

section Pullback

variable {B : Type w} [Category.{0} B] {Φ : B ⥤ FinPtd.{w}} {C : SSet.{w}}
  {t : C ⟶ nerve PropFam.{w}} {r : C ⟶ nerve B} (sq : IsPullback t r proj.{w} (baseMap Φ))

include sq in
/-- Let the points of `Φ b` be the pairs of an element of `ι` and a point of `Φ b₀`, and let
`f i` keep the pairs with first entry `i`.  Then the functors of the edges of the `f i`
identify the fibre over `b` with the `ι`-th power of the fibre over `b₀`. -/
theorem isIso_pi_lift_pullPushMap_of_prod {ι : Type} (b b₀ : B) (f : ι → (b ⟶ b₀))
    (e : ι × Fin (Φ.obj b₀).card ≃ Fin (Φ.obj b).card)
    (he : ∀ i a m, Φ.map (f i) a = some m ↔ a = e (i, m))
    [HasProduct fun _ : ι => nerve (Fibre.{w} (Φ.obj b₀).card)]
    [HasProduct fun _ : ι => (fibre r (nerveVertex b₀) : SSet.{w})] :
    IsIso (Pi.lift fun i => pullPushMap sq (f i)) := by
  have h1 := isIso_pi_lift_nerveMap_pushFunctor_of_prod.{w} e (fun i => Φ.map (f i)) he
  have h2 : (Pi.lift fun i : ι => pullPushMap sq (f i)) =
      (pullFibreIso sq b).inv ≫ (Pi.lift fun i : ι => nerveMap (pushFunctor.{w} (Φ.map (f i)))) ≫
        Limits.Pi.map (fun _ : ι => (pullFibreIso sq b₀).hom) := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    simp [pullPushMap]
  rw [h2]
  infer_instance

/-- The family at the target of an edge of a fibre holds wherever that at the source holds. -/
theorem fibreMem_δ_zero_of_δ_one (b : B) (E : (fibre r (nerveVertex b) : SSet.{w}) _⦋1⦌)
    (a : Fin (Φ.obj b).card) (h : fibreMem sq b ((fibre r (nerveVertex b) : SSet.{w}).δ 1 E) a) :
    fibreMem sq b ((fibre r (nerveVertex b) : SSet.{w}).δ 0 E) a := by
  obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective ((pullFibreIso sq b).inv.app _ E)
  rw [fibreMem, δ_naturality_apply, hf] at h ⊢
  exact f.down a h

/-- Naturally equivalent maps to a fibre have the same families at every vertex. -/
theorem fibreMem_iff_of_areNaturallyEquivalent (b : B) {X : SSet.{w}}
    {f g : X ⟶ (fibre r (nerveVertex b) : SSet.{w})} (h : AreNaturallyEquivalent f g)
    (z : X _⦋0⦌) (a : Fin (Φ.obj b).card) :
    fibreMem sq b (f.app _ z) a ↔ fibreMem sq b (g.app _ z) a := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  have h1 := δ_one_component H z
  have h0 := δ_zero_component H z
  constructor
  · intro hv
    rw [← h0]
    exact fibreMem_δ_zero_of_δ_one sq b _ a (by rw [h1]; exact hv)
  · intro hv
    obtain ⟨g', -, -, -⟩ := hH z
    have hg := fibreMem_δ_zero_of_δ_one sq b g'.edge a
    rw [g'.src_eq, g'.tgt_eq] at hg
    rw [← h1]
    exact hg (by rw [h0]; exact hv)

end Pullback

/-! ### Blocks indexed by cells -/

section Cells

variable {n : ℕ} {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}} {C : SSet.{u}}
  {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}

/-- A pullback of the truth values along the nerve of `Φ` is an infinity-category with `n`
compatible tensor products when the points over every `I` are the pairs of a cell and a point
over the corolla, each cell morphism keeping the points of its cell. -/
theorem isDeltaMonoidal_of_cellwise (sq : IsPullback t p proj.{u} (baseMap Φ))
    (hΦ : ∀ I : Fin n → SimplexCategory,
      ∃ e : DeltaN.Cell I × Fin (Φ.obj (op (DeltaN.corolla n))).card ≃
          Fin (Φ.obj (op (DeltaN.of I))).card,
        ∀ c a m, Φ.map (DeltaN.cellHom I c).op a = some m ↔ a = e (c, m)) :
    IsDeltaMonoidal n p where
  isCoCartesianFibration := isCoCartesianFibration_snd sq
  segal I := by
    obtain ⟨e, he⟩ := hΦ I
    refine ⟨fun c => pullPushMap sq (DeltaN.cellHom I c).op,
      fun c => isAssociatedFunctor_pullPushMap sq _, ?_⟩
    have := isIso_pi_lift_pullPushMap_of_prod sq (op (DeltaN.of I)) (op (DeltaN.corolla n))
      (fun c => (DeltaN.cellHom I c).op) e he
    have hp : InnerFibration p := (isCoCartesianFibration_snd sq).1
    exact @isEquivalence_of_isIso _ _ _ this (@quasicategory_fibre _ _ _ hp _)

end Cells

section Good

variable {Φ : (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.{u}} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}}
  {p : C ⟶ NDelta.{u} 1}

/-- When the points over `[2]` are the pairs of a cell and a point over `[1]`, and the active
morphism `[1] ⟶ [2]` forgets the cell, a tensor product of two maps has at every point the
disjunction of the members of the two maps. -/
theorem fibreMem_of_isBinaryTensor (sq : IsPullback t p proj.{u} (baseMap Φ))
    (e : DeltaN.Cell DeltaN.two × Fin (Φ.obj (op (DeltaN.corolla 1))).card ≃
      Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card)
    (he : ∀ c a m, Φ.map (DeltaN.cellHom DeltaN.two c).op a = some m ↔ a = e (c, m))
    (hm : ∀ c m, Φ.map (@Quiver.Hom.op (DeltaN.{u} 1) _ (DeltaN.corolla 1)
      (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) (e (c, m)) = some m)
    {A B G : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hG : IsBinaryTensor p A B G) (z : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (m : Fin (Φ.obj (op (DeltaN.corolla 1))).card) :
    fibreMem sq (op (DeltaN.corolla 1)) (G.app _ z) m ↔
      fibreMem sq (op (DeltaN.corolla 1)) (A.app _ z) m ∨
        fibreMem sq (op (DeltaN.corolla 1)) (B.app _ z) m := by
  obtain ⟨F, T, L, hF, hT, rfl, hA, hB⟩ := hG
  obtain ⟨q, hq⟩ := exists_eq_fibreVertex sq (op (DeltaN.of DeltaN.two)) (L.app _ z)
  have hFi : ∀ i, fibreMem sq (op (DeltaN.corolla 1)) ((L ≫ F i).app _ z) m ↔
      q (e (fun _ => i, m)) := fun i => by
    refine (iff_of_eq ((congrArg (fun y => fibreMem sq (op (DeltaN.corolla 1)) y m)
      ((congrArg ((F i).app _) hq).trans
        (IsAssociatedFunctor.app_fibreVertex sq (hF i) q))).trans
      (congrFun (fibreMem_fibreVertex sq _ _) m))).trans ?_
    exact ⟨fun ⟨a, ha, hqa⟩ => (he _ a m).1 ha ▸ hqa, fun hqa => ⟨_, (he _ _ m).2 rfl, hqa⟩⟩
  have hTz : fibreMem sq (op (DeltaN.corolla 1)) ((L ≫ T).app _ z) m ↔
      q (e (fun _ => 0, m)) ∨ q (e (fun _ => 1, m)) := by
    refine (iff_of_eq ((congrArg (fun y => fibreMem sq (op (DeltaN.corolla 1)) y m)
      ((congrArg (T.app _) hq).trans (IsAssociatedFunctor.app_fibreVertex sq hT q))).trans
      (congrFun (fibreMem_fibreVertex sq _ _) m))).trans ⟨?_, ?_⟩
    · rintro ⟨a, ha, hqa⟩
      obtain ⟨⟨c, m'⟩, rfl⟩ := e.surjective a
      obtain rfl : m' = m := Option.some_injective _ ((hm c m').symm.trans ha)
      have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      have hc : c = fun _ => c 0 := funext fun j => by rw [Subsingleton.elim j 0]
      rcases key (c 0) with h | h <;> rw [h] at hc <;> subst hc
      · exact Or.inl hqa
      · exact Or.inr hqa
    · rintro (hq' | hq') <;> exact ⟨_, hm _ m, hq'⟩
  exact hTz.trans (or_congr
    ((hFi 0).symm.trans (fibreMem_iff_of_areNaturallyEquivalent sq _ hA z m))
    ((hFi 1).symm.trans (fibreMem_iff_of_areNaturallyEquivalent sq _ hB z m)))

/-- A monoidal pullback of the truth values along the nerve of `Φ`, in which the points over
`[2]` are the pairs of a cell and a point over `[1]` and the active morphism forgets the cell,
has good relative tensor products: every diagram has the disjunctions as a colimit, and
disjunction with a fixed object preserves the colimits of non-empty diagrams. -/
theorem hasGoodRelativeTensorProducts_of_cellwise (sq : IsPullback t p proj.{u} (baseMap Φ))
    (hp : IsDeltaMonoidal 1 p)
    (e : DeltaN.Cell DeltaN.two × Fin (Φ.obj (op (DeltaN.corolla 1))).card ≃
      Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card)
    (he : ∀ c a m, Φ.map (DeltaN.cellHom DeltaN.two c).op a = some m ↔ a = e (c, m))
    (hm : ∀ c m, Φ.map (@Quiver.Hom.op (DeltaN.{u} 1) _ (DeltaN.corolla 1)
      (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) (e (c, m)) = some m) :
    HasGoodRelativeTensorProducts p := by
  refine ⟨hp, fun A d G _ _ _ _ => ⟨?_, fun h x y T _ hcol hT => ?_⟩⟩
  · obtain ⟨h, x, h₀, hc⟩ := exists_isColimitCocone_pullFibre sq (op (DeltaN.corolla 1)) d
    exact ⟨h, x, h₀, hc⟩
  obtain ⟨hx, hsup⟩ := (isColimitCocone_fibre_iff sq (op (DeltaN.corolla 1)) h x).1 hcol
  have hTmem : ∀ z m, fibreMem sq (op (DeltaN.corolla 1)) (T.app _ z) m ↔
      fibreMem sq (op (DeltaN.corolla 1)) z m ∨ fibreMem sq (op (DeltaN.corolla 1)) y m := by
    intro z m
    have hc : fibreMem sq (op (DeltaN.corolla 1))
        ((const y : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p).app _ z) m ↔
        fibreMem sq (op (DeltaN.corolla 1)) y m :=
      iff_of_eq (congrArg (fun v => fibreMem sq (op (DeltaN.corolla 1)) v m)
        (const_app_vertex y z))
    rcases hT with hT | hT
    · exact (fibreMem_of_isBinaryTensor sq e he hm hT z m).trans (or_congr Iff.rfl hc)
    · exact (fibreMem_of_isBinaryTensor sq e he hm hT z m).trans
        ((or_congr hc Iff.rfl).trans or_comm)
  refine (isColimitCocone_fibre_iff sq (op (DeltaN.corolla 1)) (h ≫ T) (T.app _ x)).2
    ⟨ι₁_comp_comp_eq_const T hx, fun m hv => ?_⟩
  rcases (hTmem x m).1 hv with hv | hv
  · obtain ⟨j, hj⟩ := hsup m hv
    exact ⟨j, (hTmem _ m).2 (Or.inl hj)⟩
  · exact ⟨NDelta.corolla 1, (hTmem _ m).2 (Or.inr hv)⟩

end Good

/-! ### Split functors -/

namespace Split

variable {B : Type w} [Category.{0} B] {Φ Ψ : B ⥤ FinPtd.{w}} {k : ℕ} (S : Split Φ Ψ k)

/-- Two morphisms to an object with one point in each component send a point to the same
point, if the first keeps it and the second keeps its component. -/
theorem map_eq_some_of_isSome {b b₀ : B} (h₀ : (Ψ.obj b₀).card = 1) {g g' : b ⟶ b₀} {β : Fin k}
    {x : Fin (Ψ.obj b).card} {m : Fin (Φ.obj b₀).card}
    (h : Φ.map g (S.equiv b (β, x)) = some m) (hg' : (Ψ.map g' x).isSome) :
    Φ.map g' (S.equiv b (β, x)) = some m := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hg'
  obtain ⟨z', -, rfl⟩ := Option.map_eq_some_iff.1 ((S.map_equiv g β x).symm.trans h)
  obtain rfl : z = z' := (Fin.subsingleton_iff_le_one.2 h₀.le).elim _ _
  exact (S.map_equiv g' β x).trans (congrArg (Option.map _) hz)

include S in
/-- If the points of `Ψ b` are indexed by `ι`, each `f i` keeping the point of `i`, and `Ψ b₀`
has one point, then the points of `Φ b` are the pairs of an index and a point of `Φ b₀`. -/
theorem exists_prodEquiv {ι : Type} {b b₀ : B} (h₀ : (Ψ.obj b₀).card = 1)
    (f : ι → (b ⟶ b₀))
    (he : ∃ e : ι ≃ Fin (Ψ.obj b).card, ∀ i a, (Ψ.map (f i) a).isSome ↔ a = e i) :
    ∃ e : ι × Fin (Φ.obj b₀).card ≃ Fin (Φ.obj b).card,
      ∀ i a m, Φ.map (f i) a = some m ↔ a = e (i, m) := by
  obtain ⟨e, he⟩ := he
  have : Subsingleton (Fin (Ψ.obj b₀).card) := Fin.subsingleton_iff_le_one.2 h₀.le
  let z₀ : Fin (Ψ.obj b₀).card := ⟨0, h₀ ▸ Nat.one_pos⟩
  let q : Fin k × Fin (Ψ.obj b₀).card ≃ Fin k :=
    { toFun := Prod.fst
      invFun := fun β => (β, z₀)
      left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  refine ⟨(Equiv.prodComm _ _).trans
    ((((S.equiv b₀).symm.trans q).prodCongr e).trans (S.equiv b)), fun i a m => ?_⟩
  obtain ⟨⟨β, x⟩, rfl⟩ := (S.equiv b).surjective a
  obtain ⟨⟨β', z⟩, rfl⟩ := (S.equiv b₀).surjective m
  have hr : (S.equiv b) ((((S.equiv b₀).symm.trans q).prodCongr e)
      ((Equiv.prodComm ι _) (i, S.equiv b₀ (β', z)))) = S.equiv b (β', e i) := by
    simp [q]
  refine Iff.trans ?_ (Eq.congr_right hr).symm
  rw [S.map_equiv, Option.map_eq_some_iff]
  constructor
  · rintro ⟨z', hz, h⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj ((S.equiv b₀).injective h)
    rw [(he i x).1 (Option.isSome_iff_exists.2 ⟨z', hz⟩)]
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((S.equiv b).injective h)
    obtain ⟨z', hz⟩ := Option.isSome_iff_exists.1 ((he i _).2 rfl)
    exact ⟨z', hz, by rw [Subsingleton.elim z' z]⟩

section Delta

variable {n : ℕ} {Φ Ψ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}} {k : ℕ} {C : SSet.{u}}
  {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}

/-- A pullback of the truth values along the nerve of a functor split into copies of the cut
functor is an infinity-category with `n` compatible tensor products. -/
theorem isDeltaMonoidal (S : Split Φ (DeltaN.cut.{u} n) k)
    (sq : IsPullback t p proj.{u} (baseMap Φ)) : IsDeltaMonoidal n p :=
  isDeltaMonoidal_of_cellwise sq fun I =>
    S.exists_prodEquiv (DeltaN.numCells_corolla.{u} n) (fun c => (DeltaN.cellHom I c).op)
      ⟨DeltaN.cellEquiv I, fun c a => DeltaN.cut_map_cellHom_isSome_iff I c a⟩

/-- The underlying monoidal infinity-categories of a pullback of the truth values along the
nerve of a functor split into copies of the cut functor have good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal
    (S : Split Φ (DeltaN.cut.{u} n) k) (sq : IsPullback t p proj.{u} (baseMap Φ)) {i : Fin n}
    {D : SSet.{u}} {r : D ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal p i r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t', sq'⟩ := hr
  have sq₁ : IsPullback (t' ≫ t) r proj.{u} (baseMap ((DeltaN.incl.{u} i).op ⋙ Φ)) :=
    sq'.paste_horiz sq
  let S₁ := S.whiskerLeft (DeltaN.incl.{u} i).op
  have hcells : ∀ I : Fin 1 → SimplexCategory, ∃ e, ∀ c a m, _ := fun I =>
    S₁.exists_prodEquiv (card_cut_incl_corolla.{u} i) (fun c => (DeltaN.cellHom I c).op)
      (exists_cellEquiv_cut_incl i I)
  obtain ⟨e, he⟩ := hcells DeltaN.two
  refine hasGoodRelativeTensorProducts_of_cellwise sq₁
    (isDeltaMonoidal_of_cellwise sq₁ hcells) e he fun c m => ?_
  obtain ⟨⟨β, x⟩, hx⟩ := (S₁.equiv _).surjective (e (c, m))
  rw [← hx]
  exact S₁.map_eq_some_of_isSome (card_cut_incl_corolla.{u} i)
    (hx.symm ▸ (he c _ m).2 rfl) (cut_incl_mul_isSome i x)

end Delta

end Split

end InfinityCat.PropFam
