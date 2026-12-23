import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepFibration
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.LocallyCoCartesian

/-!
# Restriction to kept colours preserves edges that fill horns over their images

A horn of kept colours over the collapsed image of an edge of a family on correspondences lifts to
a horn of the family: the parts with kept output carry the given sections, the others those of the
degenerate simplices of the edge.  The two agree on the parts of the first level, the only ones
with kept and other outputs in one simplex, as positions sent to kept ones are kept and an
invertible operator keeps and reflects this.  So restriction to kept colours preserves filling
horns over the image, as soon as every point over kept operations is a kept point.

## Main results

* `LanglandsTheory.AgreesOffKept`: two objects agree on the parts whose output is not kept.
* `LanglandsTheory.exists_horn_lift`: the lifted horn.
* `LanglandsTheory.fillsHornsOverEdge_keep`: restriction of full subfamilies to kept colours
  preserves edges that fill horns over their images.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {n : ℕ}
  {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')

section Kept

variable {σ : ComposableArrows O n}

/-- The output of the part is among the kept positions. -/
abbrev IsKept (x : SubOperation π σ) : Prop :=
  ∃ b, ι.toFun _ b = x.root

/-- A part inside a part with kept output has kept output. -/
theorem isKept_of_hom {x y : SubOperation π σ} (f : x ⟶ y) (h : IsKept ι x) : IsKept ι y := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha, -⟩ := (ι.map_eq_some _ y.root b).1 (f.map_root.trans (congrArg some hb.symm))
  exact ⟨a, ha⟩

/-- A part around a part with kept output has kept output when the operator between their last
levels is invertible. -/
theorem isKept_of_hom_of_isIso {x y : SubOperation π σ} (f : x ⟶ y)
    [IsIso (σ.map (homOfLE f.last_le))] (h : IsKept ι y) : IsKept ι x := by
  obtain ⟨b, hb⟩ := h
  have e : positionMap π (σ.map (homOfLE f.last_le) ≫ inv (σ.map (homOfLE f.last_le))) y.root =
      some y.root := by
    rw [IsIso.hom_inv_id, positionMap_id]
  rw [positionMap_comp, f.map_root, Option.bind_some, ← hb] at e
  obtain ⟨a, ha, -⟩ := (ι.map_eq_some _ x.root b).1 e
  exact ⟨a, ha⟩

end Kept

variable (hsurj : ∀ (d : SimplexCategoryᵒᵖ) (w : W.obj d)
  (τ : ComposableArrows (KeptOperation ι) d.unop.len),
    ω.app d w = τ ⋙ KeptOperation.toWhole ι → ∃ a, α.app d a = w)

include hsurj in
/-- A point over parts with kept outputs is the image of a kept point. -/
theorem exists_keep_eq {σ : ComposableArrows O n} {d : SimplexCategoryᵒᵖ}
    (z : (partPoints ω σ).obj d) (hz : ∀ k, IsKept ι (partAt ω σ z k)) :
    ∃ b, (partPoints.keep ι α hω σ).app d b = z := by
  let F := (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z
  choose r hr using hz
  let y : ∀ _ : Fin (d.unop.len + 1), SubOperation π' (σ ⋙ Φ) := fun k =>
    ⟨(F.obj k).first, (F.obj k).level, (F.obj k).last, (F.obj k).first_le, (F.obj k).le_last, r k⟩
  have hy : ∀ k, (SubOperation.keep ι σ).obj (y k) = F.obj k := fun k => by
    change SubOperation.mk _ _ _ _ _ (ι.toFun _ (r k)) = F.obj k
    rw [hr k]
  have hhom : ∀ {k l : Fin (d.unop.len + 1)} (f : k ⟶ l), Nonempty (y k ⟶ y l) := fun {k l} f => by
    have hf := (F.map f).map_root
    change positionMap π _ (partAt ω σ z l).root = some (partAt ω σ z k).root at hf
    rw [← hr k, ← hr l] at hf
    obtain ⟨a, ha, hb⟩ := (ι.map_eq_some _ _ _).1 hf
    obtain rfl := (ι.strictMono _).injective ha
    exact ⟨⟨(F.map f).first_le, (F.map f).level_le, (F.map f).last_le, hb⟩⟩
  let G : ComposableArrows (SubOperation π' (σ ⋙ Φ)) d.unop.len :=
    { obj := y
      map := fun f => (hhom f).some
      map_id := fun _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
      map_comp := fun _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _ }
  have hG : G ⋙ SubOperation.keep ι σ = F :=
    CategoryTheory.Functor.ext hy fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  let w := (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app d z
  have hw : ω.app d w = (G ⋙ SubOperation.toKeptOperation ι σ) ⋙ KeptOperation.toWhole ι := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) d) z).symm.trans ?_
    exact (congrArg (fun T : ComposableArrows (SubOperation π σ) d.unop.len =>
      T ⋙ SubOperation.toOperation σ) hG).symm
  obtain ⟨a, ha⟩ := hsurj d w _ hw
  have : (KeptOperation.toWhole ι).Faithful := ⟨fun {_ _} _ _ h => h⟩
  have hinj : Function.Injective (KeptOperation.toWhole ι).obj := by
    rintro ⟨s, t, f, r⟩ ⟨s', t', f', r'⟩ h
    change Operation.mk s t f _ = Operation.mk s' t' f' _ at h
    obtain ⟨rfl, rfl, h₁, h₂⟩ := (Operation.mk.injEq ..).mp h
    obtain rfl := eq_of_heq h₁
    obtain rfl := (ι.strictMono _).injective (eq_of_heq h₂)
    rfl
  have hfst : (pullback.fst (nerveMap (KeptOperation.toKept ι)) ω').app d a =
      G ⋙ SubOperation.toKeptOperation ι σ := by
    refine nerveMap_app_injective _ hinj d ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hω d) a).symm.trans ?_
    exact (congrArg (ω.app d) ha).trans hw
  have hsnd : ω'.app d ((pullback.snd (nerveMap (KeptOperation.toKept ι)) ω').app d a) =
      G ⋙ SubOperation.toOperation (σ ⋙ Φ) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := nerveMap (KeptOperation.toKept ι)) (g := ω')) d) a).symm.trans ?_
    refine (congrArg (fun T : ComposableArrows (KeptOperation ι) d.unop.len =>
      T ⋙ KeptOperation.toKept ι) hfst).trans ?_
    exact congrArg (G ⋙ ·) (SubOperation.toKeptOperation_toKept ι σ)
  obtain ⟨b, hb₁, hb₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (nerveMap (SubOperation.toOperation (σ ⋙ Φ))) ω') G _ hsnd.symm
  refine ⟨b, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (partPoints.keep_fst ι α hω σ) d) b).trans ?_
    exact (congrArg (fun T : ComposableArrows (SubOperation π' (σ ⋙ Φ)) d.unop.len =>
      T ⋙ SubOperation.keep ι σ) hb₁).trans hG
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (partPoints.keep_snd ι α hω σ) d) b).trans ?_
    refine (congrArg (α.app d) (?_ : (partPoints.toKept ι σ).app d b = a)).trans ha
    have e₁ : partPoints.toKept ι σ ≫ pullback.fst (nerveMap (KeptOperation.toKept ι)) ω' =
        pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation ι σ) := pullback.lift_fst _ _ _
    have e₂ : partPoints.toKept ι σ ≫ pullback.snd (nerveMap (KeptOperation.toKept ι)) ω' =
        pullback.snd _ _ := pullback.lift_snd _ _ _
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ d) b).trans ?_
      exact (congrArg (fun T : ComposableArrows (SubOperation π' (σ ⋙ Φ)) d.unop.len =>
        T ⋙ SubOperation.toKeptOperation ι σ) hb₁).trans hfst.symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ d) b).trans hb₂

/-- A section on the parts over `A` is a map from `A` to the family. -/
theorem exists_map_of_section (σ : ComposableArrows O n) {A : (Δ[n] : SSet.{w}).Subcomplex}
    (k : (partsOver ω σ A : SSet.{w}) ⟶ E)
    (hk : k ≫ p = (partsOver ω σ A).ι ≫ partPoints.base ω β σ)
    (hM : ∀ e : (partsOver ω σ A : SSet.{w}) _⦋1⦌, e.1 ∈ levelEdges ω σ →
      IsCoCartesianEdge p (k.app _ e)) :
    ∃ f : (A : SSet.{w}) ⟶ correspondenceFamily ω β p,
      f ≫ correspondenceFamily.proj ω β p = A.ι ≫ SSet.yonedaEquiv.symm σ ∧
      ∀ (m : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (hA : simplexOf θ ∈ A.obj (op ⦋m⦌)),
        ∃ hs, f.app (op ⦋m⦌) ⟨simplexOf θ, hA⟩ = ⟨σ.whiskerLeft θ.monotone.functor,
          ⟨Subcomplex.lift (partPoints.restrict ω σ θ)
            (fun _ _ ⟨a, ha⟩ => ha ▸ restrict_mem_partsOver ω σ hA a) ≫ k, hs⟩⟩ := by
  let sec : ∀ {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (_ : simplexOf θ ∈ A.obj (op ⦋m⦌)),
      (partPoints ω (σ.whiskerLeft θ.monotone.functor) ⟶ E) := fun θ hA =>
    Subcomplex.lift (partPoints.restrict ω σ θ)
      (fun _ _ ⟨a, ha⟩ => ha ▸ restrict_mem_partsOver ω σ hA a) ≫ k
  have hsec : ∀ {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (hA : simplexOf θ ∈ A.obj (op ⦋m⦌)),
      IsCorrespondenceSection ω β p (σ.whiskerLeft θ.monotone.functor) (sec θ hA) := by
    refine fun θ hA => ⟨?_, fun e he => hM _ ?_⟩
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hk).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans (partPoints.restrict_base ω β σ θ)
    · change (partAt ω σ ((partPoints.restrict ω σ θ).app _ e) 0).level =
        (partAt ω σ ((partPoints.restrict ω σ θ).app _ e) 1).level
      rw [partAt_restrict, partAt_restrict]
      exact congrArg θ he
  refine ⟨{ app := fun d => ↾fun x => ⟨σ.whiskerLeft
              (stdSimplex.objEquiv x.1).toOrderHom.monotone.functor,
              ⟨sec (m := d.unop.len) (stdSimplex.objEquiv x.1).toOrderHom x.2,
                hsec (m := d.unop.len) (stdSimplex.objEquiv x.1).toOrderHom x.2⟩⟩
            naturality := fun d d' φ => ?_ }, ?_, fun m θ hA => ⟨hsec θ hA, rfl⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.mk_congr ?_ _ _
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ k) ((cancel_mono (partsOver ω σ A).ι).1 ?_)
    refine (Subcomplex.lift_ι _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (partPoints.restrict_comp ω σ φ.unop.toOrderHom _).trans
      (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).symm
  · rfl

include hsurj hβ in
/-- **Kept sections and a section of the chain glue** on the parts over `A` when they agree on the
kept parts whose last level is low, the operators out of the other levels being invertible. -/
theorem exists_glued_section [Mono α] (σ : ComposableArrows O n)
    (A : (Δ[n] : SSet.{w}).Subcomplex) (low : Fin (n + 1) → Prop)
    (hiso : ∀ (a b : Fin (n + 1)) (h : a ≤ b), ¬ low a → IsIso (σ.map (homOfLE h)))
    (k' : (partsOver ω' (σ ⋙ Φ) A : SSet.{w}) ⟶ E)
    (hk'p : k' ≫ p = (partsOver ω' (σ ⋙ Φ) A).ι ≫ partPoints.base ω' β' (σ ⋙ Φ))
    (hk'M : ∀ e : (partsOver ω' (σ ⋙ Φ) A : SSet.{w}) _⦋1⦌,
      e.1 ∈ levelEdges ω' (σ ⋙ Φ) → IsCoCartesianEdge p (k'.app _ e))
    (r : partPoints ω σ ⟶ E) (hr : IsCorrespondenceSection ω β p σ r)
    (hagree : ∀ (d : SimplexCategoryᵒᵖ) (b : (partsOver ω' (σ ⋙ Φ) A : SSet.{w}).obj d),
      (∀ j, low (partAt ω' (σ ⋙ Φ) b.1 j).last) →
        k'.app d b = r.app d ((partPoints.keep ι α hω σ).app d b.1)) :
    ∃ k : (partsOver ω σ A : SSet.{w}) ⟶ E,
      k ≫ p = (partsOver ω σ A).ι ≫ partPoints.base ω β σ ∧
      (∀ e : (partsOver ω σ A : SSet.{w}) _⦋1⦌, e.1 ∈ levelEdges ω σ →
        IsCoCartesianEdge p (k.app _ e)) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (b : (partsOver ω' (σ ⋙ Φ) A : SSet.{w}).obj d)
        (h : (partPoints.keep ι α hω σ).app d b.1 ∈ (partsOver ω σ A).obj d),
        k.app d ⟨_, h⟩ = k'.app d b) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (z : (partsOver ω σ A : SSet.{w}).obj d),
        (∀ b : (partsOver ω' (σ ⋙ Φ) A : SSet.{w}).obj d,
          (partPoints.keep ι α hω σ).app d b.1 = z.1 → k'.app d b = r.app d z.1) →
        k.app d z = r.app d z.1 := by
  let R : (partPoints ω σ).Subcomplex :=
    { obj := fun d => {z | ∀ j, IsKept ι (partAt ω σ z j) → low (partAt ω σ z j).last}
      map := fun {d d'} g z hz j hj => by
        rw [partAt_map] at hj ⊢
        exact hz _ hj }
  let P := partsOver ω σ A
  let φ := partPoints.keep ι α hω σ
  let j := (partsOver ω' (σ ⋙ Φ) A).ι ≫ φ
  have hφ : Mono φ := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 (keep_app_injective ι α hω σ d)
  let Q₁ := Subcomplex.range j
  let g : (Q₁ : SSet.{w}) ⟶ E := inv (Subfunctor.toRange j) ≫ k'
  have hg : ∀ (d : SimplexCategoryᵒᵖ) (b : (partsOver ω' (σ ⋙ Φ) A : SSet.{w}).obj d)
      (h : j.app d b ∈ Q₁.obj d), g.app d ⟨j.app d b, h⟩ = k'.app d b := fun d b h => by
    have e : Subfunctor.toRange j ≫ g = k' := IsIso.hom_inv_id_assoc _ _
    rw [← e]
    rfl
  let Q₂ := R ⊓ P
  obtain ⟨k₀, hk₀₁, hk₀₂⟩ := exists_desc_sup Q₁ Q₂ g (Q₂.ι ≫ r) fun d z h₁ h₂ => by
    obtain ⟨b, rfl⟩ := h₁
    refine (hg d b _).trans (hagree d b fun l => ?_)
    have hl := h₂.1 l
    change IsKept ι (partAt ω σ (φ.app d b.1) l) → low (partAt ω σ (φ.app d b.1) l).last at hl
    rw [partAt_keep] at hl
    exact hl ⟨_, rfl⟩
  have hP : P ≤ Q₁ ⊔ Q₂ := fun d z hz => by
    by_cases hR : z ∈ R.obj d
    · exact Or.inr ⟨hR, hz⟩
    · change ¬ ∀ j, _ → _ at hR
      push Not at hR
      obtain ⟨l₀, hk, hk0⟩ := hR
      let F := (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z
      obtain ⟨b, hb⟩ := exists_keep_eq ι α hω hsurj z fun l => by
        rcases le_total l₀ l with hle | hle
        · exact isKept_of_hom ι (F.map (homOfLE hle)) hk
        · have := hiso _ _ (F.map (homOfLE hle)).last_le hk0
          exact isKept_of_hom_of_isIso ι (F.map (homOfLE hle)) hk
      subst hb
      exact Or.inl ⟨⟨b, (keep_mem_partsOver_iff ι α hω σ A b).1 hz⟩, rfl⟩
  let k : (P : SSet.{w}) ⟶ E := Subcomplex.homOfLE hP ≫ k₀
  have hkR : ∀ (d : SimplexCategoryᵒᵖ) (z : (P : SSet.{w}).obj d), z.1 ∈ R.obj d →
      k.app d z = r.app d z.1 := fun d z hz => hk₀₂ d z.1 ⟨hz, z.2⟩
  have hkK : ∀ (d : SimplexCategoryᵒᵖ) (b : (partsOver ω' (σ ⋙ Φ) A : SSet.{w}).obj d)
      (h : φ.app d b.1 ∈ P.obj d), k.app d ⟨φ.app d b.1, h⟩ = k'.app d b :=
    fun d b h => (hk₀₁ d _ ⟨b, rfl⟩).trans (hg d b _)
  refine ⟨k, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_, ?_, hkK, fun d z hz' => ?_⟩
  · rintro ⟨z, hz⟩
    rcases hP d hz with ⟨b, rfl⟩ | ⟨hR, -⟩
    · refine (congrArg (p.app d) (hkK d b hz)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hk'p d) b).trans ?_
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (partPoints.keep_base ι α hω hβ σ) d) b.1).symm
    · refine (congrArg (p.app d) (hkR d ⟨z, hz⟩ hR)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hr.1 d) z
  · rintro ⟨z, hz⟩ he
    rcases hP _ hz with ⟨b, rfl⟩ | ⟨hR, -⟩
    · exact (congrArg (IsCoCartesianEdge p) (hkK _ b hz)).mpr
        (hk'M b ((keep_mem_levelEdges_iff ι α hω σ b.1).1 he))
    · exact (congrArg (IsCoCartesianEdge p) (hkR _ ⟨z, hz⟩ hR)).mpr (hr.2 _ he)
  · obtain ⟨z, hz⟩ := z
    rcases hP d hz with ⟨b, rfl⟩ | ⟨hR, -⟩
    · exact (hkK d b hz).trans (hz' b rfl)
    · exact hkR d ⟨z, hz⟩ hR

/-- A simplex of a nerve read along a map of levels. -/
theorem map_comp_yonedaEquiv_symm {m : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (x : (nerve O : SSet.{w}) _⦋n⦌) :
    stdSimplex.map θ ≫ SSet.yonedaEquiv.symm x =
      (SSet.yonedaEquiv (X := nerve O)).symm (x.whiskerLeft θ.toOrderHom.monotone.functor) :=
  (SSet.yonedaEquiv_symm_naturality_left _ _).trans rfl

/-- Two objects agree on the parts whose output is not kept. -/
def AgreesOffKept (x y : (correspondenceFamily ω β p) _⦋0⦌) : Prop :=
  ∃ h : x.1 = y.1, ∀ (d : SimplexCategoryᵒᵖ) (a : (partPoints ω x.1).obj d),
    (∀ k, ¬ IsKept ι (partAt ω x.1 a k)) →
      x.2.1.app d a = (eqToHom (congrArg (partPoints ω) h) ≫ y.2.1).app d a

/-- Restrictions of an edge along equal maps give objects that agree on all parts. -/
theorem restrict_app_congr {m : ℕ} {f : ComposableArrows O 1} (s : partPoints ω f ⟶ E)
    {θ θ' : Fin (m + 1) →o Fin 2} (h : θ = θ') (d : SimplexCategoryᵒᵖ)
    (a : (partPoints ω (f.whiskerLeft θ.monotone.functor)).obj d) :
    s.app d ((partPoints.restrict ω f θ).app d a) =
      (eqToHom (congrArg (fun t : Fin (m + 1) →o Fin 2 =>
        partPoints ω (f.whiskerLeft t.monotone.functor)) h) ≫
          partPoints.restrict ω f θ' ≫ s).app d a := by
  subst h
  rfl

include hsurj in
/-- **A horn of kept colours over the collapsed image of an edge lifts** to a horn that starts
with the edge and agrees with its end off the kept parts after the first vertex. -/
theorem exists_horn_lift [Mono α] (e : (correspondenceFamily ω β p) _⦋1⦌) (n : ℕ)
    (σ₀ : (Λ[n + 2, 0] : SSet.{w}) ⟶ correspondenceFamily ω' β' p)
    (hσ₀ : σ₀ ≫ correspondenceFamily.proj ω' β' p = Λ[n + 2, 0].ι ≫
      stdSimplex.map (collapseFirst n) ≫ SSet.yonedaEquiv.symm ((correspondenceFamily.proj ω' β'
        p).app _ ((correspondenceFamily.keep ι p α hω hβ).app _ e)))
    (hd : σ₀.app _ (hornInitialEdge n) = (correspondenceFamily.keep ι p α hω hβ).app _ e) :
    ∃ f : (Λ[n + 2, 0] : SSet.{w}) ⟶ correspondenceFamily ω β p,
      f ≫ correspondenceFamily.keep ι p α hω hβ = σ₀ ∧
      f ≫ correspondenceFamily.proj ω β p = Λ[n + 2, 0].ι ≫ stdSimplex.map (collapseFirst n) ≫
        SSet.yonedaEquiv.symm ((correspondenceFamily.proj ω β p).app _ e) ∧
      f.app _ (hornInitialEdge n) = e ∧
      ∀ v : (Λ[n + 2, 0] : SSet.{w}) _⦋0⦌, v.1 ≠ stdSimplex.obj₀Equiv.symm 0 →
        AgreesOffKept ι p (f.app _ v) ((correspondenceFamily ω β p).δ 0 e) := by
  obtain ⟨f₁, s⟩ := e
  let c : Fin (n + 3) →o Fin 2 := (collapseFirst n).toOrderHom
  let σ : ComposableArrows O (n + 2) := f₁.whiskerLeft c.monotone.functor
  have hc : ∀ i : Fin (n + 3), c i = 0 → i = 0 := fun i h => by
    change (if i = 0 then (0 : Fin 2) else 1) = 0 at h
    split_ifs at h with hi
    exacts [hi, absurd h (by decide)]
  have hc1 : ∀ i : Fin (n + 3), c i ≠ 0 → c i = 1 := fun i h => Fin.eq_one_of_ne_zero _ h
  let Λ' : (Δ[n + 2] : SSet.{w}).Subcomplex := Λ[n + 2, 0]
  have hbase : σ₀ ≫ correspondenceFamily.proj ω' β' p =
      Λ'.ι ≫ (SSet.yonedaEquiv (X := nerve O')).symm (σ ⋙ Φ) :=
    hσ₀.trans (congrArg (_ ≫ ·) (map_comp_yonedaEquiv_symm _ _))
  obtain ⟨k', hk'p, hk'M, hk'⟩ := exists_section_partsOver ω' β' p (σ ⋙ Φ) (A := Λ') hbase
  -- the first edge
  let ψ : Fin 2 →o Fin (n + 3) :=
    (stdSimplex.objEquiv (hornInitialEdge.{w} n).1).toOrderHom
  have hψA : simplexOf ψ ∈ Λ'.obj (op ⦋1⦌) := (hornInitialEdge n).2
  have hψ0 : ψ 0 = 0 := rfl
  have hψ1 : ψ 1 = 1 := rfl
  have hcψ : c.comp ψ = OrderHom.id := by
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    · rfl
    · change c (ψ 1) = 1
      rw [hψ1]
      exact (if_neg (show (1 : Fin (n + 3)) ≠ 0 from one_ne_zero) :
        (if (1 : Fin (n + 3)) = 0 then (0 : Fin 2) else 1) = 1)
  have hψ : Function.Injective ψ := fun i j h =>
    (DFunLike.congr_fun hcψ i).symm.trans ((congrArg c h).trans (DFunLike.congr_fun hcψ j))
  have heψ : (correspondenceFamily ω β p).map (SimplexCategory.mkHom (c.comp ψ)).op
      (⟨f₁, s⟩ : (correspondenceFamily ω β p) _⦋1⦌) = ⟨f₁, s⟩ := by
    rw [hcψ]
    exact Functor.map_id_apply _ _ _
  obtain ⟨sψ, hsψ⟩ := exists_value ω' β' p (σ ⋙ Φ) (A := Λ') hbase ψ hψA
  have hsψ' : sψ.1 = partPoints.keep ι α hω (σ.whiskerLeft ψ.monotone.functor) ≫
      partPoints.restrict ω f₁ (c.comp ψ) ≫ s.1 := by
    have h := hsψ.symm.trans (hd.trans
      (congrArg ((correspondenceFamily.keep ι p α hω hβ).app _) heψ.symm))
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  let r : partPoints ω σ ⟶ E := partPoints.restrict ω f₁ c ≫ s.1
  have hlow : ∀ (d : SimplexCategoryᵒᵖ) (b : (partsOver ω' (σ ⋙ Φ) Λ' : SSet.{w}).obj d),
      ↑(levelsOf ω' (σ ⋙ Φ) b.1) ⊆ Set.range ψ →
        k'.app d b = r.app d ((partPoints.keep ι α hω σ).app d b.1) := by
    rintro d ⟨b, hb⟩ hl
    obtain ⟨b', rfl⟩ := exists_restrict_eq ω' (σ ⋙ Φ) hψ hl
    refine (hk' 1 ψ hψ hψA sψ hsψ d b').trans ?_
    refine (congrArg (fun g => g.app d b') hsψ').trans ?_
    refine congrArg (s.1.app d) ?_
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPoints.restrict_comp ω f₁ ψ c) d) _).trans ?_
    exact congrArg ((partPoints.restrict ω f₁ c).app d) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPoints.restrict_keep ι α hω σ ψ) d) b')
  obtain ⟨k, hkp, hkM, hkK, hkR⟩ := exists_glued_section ι p α hω hβ hsurj σ Λ'
    (fun a => c a = 0) (fun a b h ha => by
      have heq : c b = c a :=
        le_antisymm ((Fin.le_last _).trans (hc1 _ ha).ge) (c.monotone h)
      have : IsIso (homOfLE (c.monotone h)) := ⟨homOfLE heq.le, rfl, rfl⟩
      exact (inferInstance : IsIso (f₁.map (homOfLE (c.monotone h)))))
    k' hk'p hk'M r (s.2.restrict _ _ _ c) fun d b hb => hlow d b (by
      refine (levelsOf_subset_iff ω' (σ ⋙ Φ) _ _).2 fun l => ?_
      have h0 : (partAt ω' (σ ⋙ Φ) b.1 l).last = 0 := hc _ (hb l)
      have hl := le_antisymm (h0 ▸ (partAt ω' (σ ⋙ Φ) b.1 l).le_last) (Fin.zero_le _)
      have hf := le_antisymm (hl ▸ (partAt ω' (σ ⋙ Φ) b.1 l).first_le) (Fin.zero_le _)
      exact ⟨⟨0, hψ0.trans hf.symm⟩, ⟨0, hψ0.trans hl.symm⟩, ⟨0, hψ0.trans h0.symm⟩⟩)
  obtain ⟨f, hfp, hf⟩ := exists_map_of_section p σ k hkp hkM
  refine ⟨f, horn.hom_ext _ _ fun i hi => ?_,
    hfp.trans (congrArg (_ ≫ ·) (map_comp_yonedaEquiv_symm _ _)).symm, ?_, fun v hv => ?_⟩
  · let θ : Fin (n + 2) →o Fin (n + 3) := (SimplexCategory.δ i).toOrderHom
    have hA : simplexOf θ ∈ Λ'.obj (op ⦋n + 1⦌) := (horn.face 0 i hi).2
    obtain ⟨t, ht⟩ := exists_value ω' β' p (σ ⋙ Φ) (A := Λ') hbase θ hA
    obtain ⟨hs, hfθ⟩ := hf (n + 1) θ hA
    refine Eq.trans ?_ ht.symm
    refine (congrArg ((correspondenceFamily.keep ι p α hω hβ).app _) hfθ).trans ?_
    refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun b => ?_
    have hb := restrict_mem_partsOver ω' (σ ⋙ Φ) hA b
    refine Eq.trans ?_ (hk' (n + 1) θ Fin.succAbove_right_injective hA t ht d b)
    refine Eq.trans ?_ (hkK d ⟨_, hb⟩ ((keep_mem_partsOver_iff ι α hω σ Λ' _).2 hb))
    refine congrArg (k.app d) (Subtype.ext ?_)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPoints.restrict_keep ι α hω σ θ) d) b
  · obtain ⟨hs, hfψ⟩ := hf 1 ψ hψA
    refine (hfψ.trans ?_).trans heψ
    refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
    refine Eq.trans ?_ (congrArg (s.1.app d) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPoints.restrict_comp ω f₁ ψ c) d) a)).symm
    refine hkR d ⟨_, restrict_mem_partsOver ω σ hψA a⟩ fun b hb => ?_
    refine (hlow d b ?_).trans (congrArg (r.app d) hb)
    rw [← levelsOf_keep ι α hω σ b.1, hb]
    exact levelsOf_restrict_subset ω σ ψ a
  · obtain ⟨i, hi, hA, rfl⟩ : ∃ (i : Fin 1 →o Fin (n + 3)) (_ : i 0 ≠ 0)
        (h : simplexOf i ∈ Λ'.obj (op ⦋0⦌)), v = ⟨simplexOf i, h⟩ :=
      ⟨(stdSimplex.objEquiv v.1).toOrderHom, fun h => hv (stdSimplex.ext _ _ fun l => by
        fin_cases l; exact h), v.2, rfl⟩
    obtain ⟨hs, hfi⟩ := hf 0 i hA
    have hci : c.comp i = (SimplexCategory.δ (0 : Fin 2)).toOrderHom := by
      refine OrderHom.ext _ _ (funext fun l => ?_)
      fin_cases l
      exact if_neg hi
    rw [hfi]
    refine ⟨congrArg (fun t : Fin 1 →o Fin 2 => f₁.whiskerLeft t.monotone.functor) hci,
      fun d a ha => ?_⟩
    refine (hkR d ⟨(partPoints.restrict ω σ i).app d a, restrict_mem_partsOver ω σ hA a⟩
      fun b hb => ?_).trans ?_
    · exfalso
      have h' := congrArg (fun z => partAt ω σ z 0) hb
      rw [partAt_keep, partAt_restrict] at h'
      have hkept : IsKept ι (σ := σ) ((SubOperation.restrict σ i).obj
          (partAt ω (σ.whiskerLeft i.monotone.functor) a 0)) := h' ▸ ⟨_, rfl⟩
      exact ha 0 hkept
    · refine (congrArg (s.1.app d) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (partPoints.restrict_comp ω f₁ i c) d) a)).symm.trans ?_
      exact restrict_app_congr s.1 hci d a

include hsurj in
/-- **Restriction to kept colours preserves filling horns over images** between full subfamilies,
when the objects of the first are found among those whose kept colours lie in the second by their
values off the kept parts. -/
theorem fillsHornsOverEdge_keep [Mono α] {P : Set ((correspondenceFamily ω β p) _⦋0⦌)}
    {P' : Set ((correspondenceFamily ω' β' p) _⦋0⦌)}
    (K : (fullSubcomplex (correspondenceFamily ω β p) P : SSet.{w}) ⟶
      fullSubcomplex (correspondenceFamily ω' β' p) P')
    (hK : K ≫ (fullSubcomplex (correspondenceFamily ω' β' p) P').ι =
      (fullSubcomplex (correspondenceFamily ω β p) P).ι ≫
        correspondenceFamily.keep ι p α hω hβ)
    (hP : ∀ x y, y ∈ P → (correspondenceFamily.keep ι p α hω hβ).app _ x ∈ P' →
      AgreesOffKept ι p x y → x ∈ P)
    {e : (fullSubcomplex (correspondenceFamily ω β p) P : SSet.{w}) _⦋1⦌}
    (he : FillsHornsOverEdge ((fullSubcomplex (correspondenceFamily ω β p) P).ι ≫
      correspondenceFamily.proj ω β p) e) :
    FillsHornsOverEdge ((fullSubcomplex (correspondenceFamily ω' β' p) P').ι ≫
      correspondenceFamily.proj ω' β' p) (K.app _ e) := by
  intro n σ₀ hσ₀ hd
  let A := fullSubcomplex (correspondenceFamily ω β p) P
  let A' := fullSubcomplex (correspondenceFamily ω' β' p) P'
  have hKe : (K.app _ e).1 = (correspondenceFamily.keep ι p α hω hβ).app _ e.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋1⦌)) e :)
  have hproj : (A'.ι ≫ correspondenceFamily.proj ω' β' p).app _ (K.app _ e) =
      (correspondenceFamily.proj ω' β' p).app _
        ((correspondenceFamily.keep ι p α hω hβ).app _ e.1) :=
    congrArg ((correspondenceFamily.proj ω' β' p).app _) hKe
  obtain ⟨f, hfk, hfp, hfe, hfv⟩ := exists_horn_lift ι p α hω hβ hsurj e.1 n (σ₀ ≫ A'.ι)
    (by rw [Category.assoc, hσ₀, hproj]) ((congrArg Subtype.val hd).trans hKe)
  have hnat : ∀ {X Y : SSet.{w}} (g : X ⟶ Y) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
      (x : X.obj d), g.app d' (X.map θ x) = Y.map θ (g.app d x) :=
    fun g _ _ θ x => NatTrans.naturality_apply g θ x
  have hmem : ∀ v : (Λ[n + 2, 0] : SSet.{w}) _⦋0⦌, f.app _ v ∈ P := by
    intro v
    by_cases hv : v.1 = stdSimplex.obj₀Equiv.symm 0
    · have hv' : v = (Λ[n + 2, 0] : SSet.{w}).δ 1 (hornInitialEdge n) := by
        refine Subtype.ext (hv.trans ?_)
        exact stdSimplex.ext _ _ fun l => by fin_cases l; rfl
      rw [hv', SSet.δ_naturality_apply, hfe]
      exact e.2 (SimplexCategory.δ 1)
    · refine hP _ _ (e.2 (SimplexCategory.δ 0)) ?_ (hfv v hv)
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hfk (op ⦋0⦌)) v
      have h' := (σ₀.app _ v).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at h'
      exact Eq.mp (congrArg (· ∈ P') h.symm) h'
  have hrange : Subcomplex.range f ≤ A := by
    rintro d _ ⟨x, rfl⟩ v
    rw [← hnat f v.op x]
    exact hmem _
  let f' : (Λ[n + 2, 0] : SSet.{w}) ⟶ A := Subcomplex.lift f hrange
  have hf' : f' ≫ A.ι = f := Subcomplex.lift_ι _ _
  obtain ⟨x, hx, hxp⟩ := he n f' (by rw [← Category.assoc, hf']; exact hfp) (Subtype.ext hfe)
  have hKp : K ≫ A'.ι ≫ correspondenceFamily.proj ω' β' p =
      (A.ι ≫ correspondenceFamily.proj ω β p) ≫ nerveMap Φ := by
    rw [← Category.assoc, hK, Category.assoc, correspondenceFamily.keep_proj, Category.assoc]
  refine ⟨x ≫ K, (cancel_mono A'.ι).1 ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hK, ← Category.assoc x, ← Category.assoc, ← Category.assoc,
      hx, hf', hfk]
  · rw [Category.assoc, hKp, ← Category.assoc, hxp, hproj, Category.assoc,
      SSet.yonedaEquiv_symm_comp]
    rfl

end LanglandsTheory
