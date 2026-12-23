import Canon.Lemmas.InfinityCat.CoherentSliceNerve
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# Fibre products over a corepresented left fibration, up to homotopy

Corepresenting vertices move along isomorphisms of the homotopy category of the base, so fibre
products over a corepresented left fibration are computed in the slice as soon as the two arrows
agree with given ones in that homotopy category.

## Main results

* `InfinityCat.exists_isStronglyInitial_of_isIso`: moving a corepresenting vertex.
* `CoherentNerve.isStronglyInitial_edgeVertex_id`, `CoherentNerve.restrictSlice_edgeVertex_id`:
  the identity in a slice of a coherent nerve and its restrictions.
* `SSet.leftFibrations.exists_isStronglyInitial_pullback_of_classes`: the transport.
-/

universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite SSet

noncomputable section

namespace InfinityCat

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- A strongly initial vertex of a left fibration moves along an isomorphism of classes of the
base. -/
theorem exists_isStronglyInitial_of_isIso [Quasicategory B] (hq : leftFibrations q)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) {v : B _⦋0⦌} (σ : hoObj (q.app _ x) ⟶ hoObj v)
    [IsIso σ] :
    ∃ (x' : X _⦋0⦌) (h : q.app _ x' = v) (j : hoObj x ⟶ hoObj x'),
      IsStronglyInitial x' ∧ imageClass q j ≫ eqToHom (congrArg hoObj h) = σ := by
  have := hq.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨x', h, j, hj⟩ := exists_hom_lift hq x σ
  refine ⟨x', h, j, ?_, hj⟩
  subst h
  obtain rfl : imageClass q j = σ := (Category.comp_id _).symm.trans hj
  have := isIso_of_isIso_imageClass hq j
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq j
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge e).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk e).2 this)).nonempty_invStruct
  exact hx.of_invStruct I

end InfinityCat

namespace CoherentNerve

open InfinityCat

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, SSet.KanComplex (sHom X Y)]

/-- The identity is strongly initial in the slice. -/
theorem isStronglyInitial_edgeVertex_id (s : C) :
    IsStronglyInitial (altSlice.edgeVertex (vertexOf s) (morphismEdge (𝟙 s))) := by
  have h := isStronglyInitial_underFamily
    (G := (Functor.const (Discrete PUnit.{max u v + 1})).obj s) ⟨PUnit.unit⟩
  rwa [toUnderSlice_underFamily_app] at h

omit [∀ X Y : C, SSet.KanComplex (sHom X Y)] in
/-- Restriction of the identity is the arrow. -/
theorem restrictSlice_edgeVertex_id {r s : C} (f : r ⟶ s) :
    (restrictSlice f).app (op ⦋0⦌) (altSlice.edgeVertex (vertexOf s) (morphismEdge (𝟙 s))) =
      altSlice.edgeVertex (vertexOf r) (morphismEdge f) := by
  let a : Discrete PUnit.{max u v + 1} := ⟨PUnit.unit⟩
  let η : (Functor.const (Discrete PUnit.{max u v + 1})).obj s ⟶ (Functor.const _).obj s := 𝟙 _
  refine (congrArg ((restrictSlice f).app _) (toUnderSlice_app_vertex η a).symm).trans ?_
  refine (congrArg (fun φ : nerve (Discrete PUnit.{max u v + 1}) ⟶ underSlice r =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm a))
    (toUnderSlice_restrictSlice η f)).trans ((toUnderSlice_app_vertex _ a).trans ?_)
  exact congrArg (fun g : r ⟶ s => altSlice.edgeVertex (vertexOf r) (morphismEdge g))
    (Category.comp_id f)

end CoherentNerve

namespace SSet.leftFibrations

open InfinityCat

/-- Composing two commutative squares with an isomorphism on the last side. -/
private theorem comp_comp_eq {C : Type*} [Category C] {x₀ x₁ g₀ a₁ v a₂ : C} {γ : x₀ ⟶ g₀}
    {ir : g₀ ⟶ a₁} {ix : x₀ ⟶ x₁} {t : x₁ ⟶ a₁} (hγ : γ ≫ ir = ix ≫ t) {j : x₀ ⟶ v}
    {i₁ : v ⟶ x₁} (hj : j ≫ i₁ = ix) {e : v ⟶ a₂} {c : a₂ ⟶ a₁} (hcl : e ≫ c = i₁ ≫ t)
    {c' : a₁ ⟶ a₂} (hc : c ≫ c' = 𝟙 _) : γ ≫ ir ≫ c' = j ≫ e := by
  rw [reassoc_of% hγ, ← hj, Category.assoc, ← reassoc_of% hcl, hc, Category.comp_id]

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The image of a class that is `σ` up to an equality of its end has the image of `σ`. -/
private theorem imageClass_comp_eqToHom_eq (p : X ⟶ S) {a b v : X _⦋0⦌} (hb : b = v)
    {t : S _⦋0⦌} (hv : p.app _ v = t) {c : hoObj a ⟶ hoObj b}
    (ir : hoObj (p.app _ a) ⟶ hoObj t)
    (h : imageClass p (c ≫ eqToHom (congrArg hoObj hb)) = ir ≫ eqToHom (congrArg hoObj hv.symm)) :
    imageClass p c ≫ eqToHom (congrArg hoObj ((congrArg (p.app _) hb).trans hv)) = ir := by
  subst hb hv
  simpa using h

/-- An edge over an identity does not change an image. -/
private theorem imageClass_comp_edge_over [Quasicategory S] [Quasicategory X] (p : X ⟶ S)
    {a b b' : X _⦋0⦌} (c : hoObj a ⟶ hoObj b) (e : Edge b b')
    (he : p.app _ e.edge = S.σ 0 (p.app _ b)) (hb : p.app _ b' = p.app _ b) {t : S _⦋0⦌}
    (ht : p.app _ b = t) {ir : hoObj (p.app _ a) ⟶ hoObj t}
    (h : imageClass p c ≫ eqToHom (congrArg hoObj ht) = ir) :
    imageClass p (c ≫ edgeClass e) ≫ eqToHom (congrArg hoObj (hb.trans ht)) = ir := by
  refine (congrArg (· ≫ _) (imageClass_comp p c (edgeClass e))).trans ?_
  rw [imageClass_of_edge_over hb.symm e he, Category.assoc, eqToHom_trans]
  exact h

/-- **Fibre products over a corepresented left fibration, up to homotopy.**  If the arrows to the
corepresenting vertices of two left fibrations over `X` agree in the homotopy category with the
images of `εa` and `εb`, their fibre product is computed by that of the two arrows in the slice
under `d`. -/
theorem exists_isStronglyInitial_pullback_of_classes [Quasicategory S] {D : SSet.{u}}
    [Quasicategory D] {T : D ⟶ S} (hT : InfinityCat.IsEquivalence T) (hp : leftFibrations p)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) {d a b : D _⦋0⦌}
    {Y P A B : SSet.{u}} {g : Y ⟶ X} {h : P ⟶ X}
    {ga : A ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)}
    {gb : B ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)}
    (hg : leftFibrations g) (hh : leftFibrations h) (hga : leftFibrations ga)
    (hgb : leftFibrations gb) {y : Y _⦋0⦌} {q : P _⦋0⦌} {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (hy : IsStronglyInitial y) (hq : IsStronglyInitial q) (ha₀ : IsStronglyInitial a₀)
    (hb₀ : IsStronglyInitial b₀) (εa : Edge d a) (εb : Edge d b)
    (hεa : ga.app _ a₀ = altSlice.edgeVertex d εa) (hεb : gb.app _ b₀ = altSlice.edgeVertex d εb)
    (ix : hoObj (p.app _ x) ⟶ hoObj (T.app _ d)) [IsIso ix]
    (ia : hoObj (p.app _ (g.app _ y)) ⟶ hoObj (T.app _ a)) [IsIso ia]
    (ib : hoObj (p.app _ (h.app _ q)) ⟶ hoObj (T.app _ b)) [IsIso ib]
    (α : hoObj x ⟶ hoObj (g.app _ y)) (hα : imageClass p α ≫ ia = ix ≫ edgeClass (εa.map T))
    (β : hoObj x ⟶ hoObj (h.app _ q)) (hβ : imageClass p β ≫ ib = ix ≫ edgeClass (εb.map T))
    {w : (pullback ga gb) _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ (z : (pullback g h) _⦋0⦌) (fa : A ⟶ Y) (fb : B ⟶ P), IsStronglyInitial z ∧
      fa ≫ g ≫ p = ga ≫ altSlice.forget _ ≫ T ∧ fb ≫ h ≫ p = gb ≫ altSlice.forget _ ≫ T ∧
      (pullback.fst g h).app _ z = fa.app _ ((pullback.fst ga gb).app _ w) ∧
      (pullback.snd g h).app _ z = fb.app _ ((pullback.snd ga gb).app _ w) ∧
      IsStronglyInitial (fa.app _ a₀) ∧
      (∃ (ja : hoObj y ⟶ hoObj (fa.app _ a₀)) (ea : (g ≫ p).app _ (fa.app _ a₀) = T.app _ a),
        imageClass (g ≫ p) ja ≫ eqToHom (congrArg hoObj ea) = ia) ∧
      ∃ (jb : hoObj q ⟶ hoObj (fb.app _ b₀)) (eb : (h ≫ p).app _ (fb.app _ b₀) = T.app _ b),
        imageClass (h ≫ p) jb ≫ eqToHom (congrArg hoObj eb) = ib := by
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨x', hxd, j, hx', hj⟩ := InfinityCat.exists_isStronglyInitial_of_isIso hp hx ix
  have key : ∀ {R : SSet.{u}} {r : R ⟶ X}, leftFibrations r → ∀ {r₀ : R _⦋0⦌},
      IsStronglyInitial r₀ → ∀ {c : D _⦋0⦌} (ε : Edge d c)
        (ir : hoObj (p.app _ (r.app _ r₀)) ⟶ hoObj (T.app _ c)) [IsIso ir]
        (γ : hoObj x ⟶ hoObj (r.app _ r₀)),
        imageClass p γ ≫ ir = ix ≫ edgeClass (ε.map T) →
          ∃ (r' : R _⦋0⦌) (γ' : Edge x' (r.app _ r')), IsStronglyInitial r' ∧
            p.app _ γ'.edge = T.app _ ε.edge ∧
            ∃ (k : hoObj r₀ ⟶ hoObj r') (ek : (r ≫ p).app _ r' = T.app _ c),
              imageClass (r ≫ p) k ≫ eqToHom (congrArg hoObj ek) = ir := by
    intro R r hr r₀ hr₀ c ε ir _ γ hγ
    obtain ⟨l, hl, hle⟩ :=
      exists_lift_edge hp x' (ε.map T).edge ((ε.map T).src_eq.trans hxd.symm)
    let e : Edge x' (X.δ 0 l) := Edge.mk l hl rfl
    have hec : p.app _ (X.δ 0 l) = T.app _ c :=
      (δ_naturality_apply p 0 l).trans ((congrArg (S.δ 0) hle).trans (ε.map T).tgt_eq)
    have hcl : imageClass p (edgeClass e) ≫ eqToHom (congrArg hoObj hec) =
        eqToHom (congrArg hoObj hxd) ≫ edgeClass (ε.map T) :=
      edgeClass_comp_eqToHom (e.map p) (ε.map T) hle hxd hec
    obtain ⟨σ, _, hσ, -⟩ := exists_iso_lift hp γ (j ≫ edgeClass e)
      (ir ≫ eqToHom (congrArg hoObj hec.symm)) (by
        refine Eq.trans ?_ (imageClass_comp p j (edgeClass e)).symm
        exact comp_comp_eq hγ hj hcl ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))
    obtain ⟨r', hr'e, k, hr', hk⟩ := InfinityCat.exists_isStronglyInitial_of_isIso hr hr₀ σ
    have := hr.innerFibration
    have : Quasicategory R := quasicategory_of_innerFibration r
    refine ⟨r', Edge.mk e.edge e.src_eq (e.tgt_eq.trans hr'e.symm), hr', hle, k,
      (congrArg (p.app _) hr'e).trans hec, ?_⟩
    rw [← imageClass_imageClass]
    exact imageClass_comp_eqToHom_eq p hr'e hec ir (hk.symm ▸ hσ)
  obtain ⟨y', α', hy', hα', ky, eky, hky⟩ := key hg hy εa ia α hα
  obtain ⟨q', β', hq', hβ', kq, ekq, hkq⟩ := key hh hq εb ib β hβ
  obtain ⟨z, fa, fb, hz, hfa, hfb, hza, hzb, hfa₀, ⟨e₁, he₁⟩, e₂, he₂⟩ :=
    exists_maps_isStronglyInitial_pullback_of_arrows hT hp hx' hxd hg hh hga hgb hy' hq' ha₀ hb₀
      εa εb hεa hεb α' hα' β' hβ' hw
  have := hg.innerFibration
  have := hh.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration g
  have : Quasicategory P := quasicategory_of_innerFibration h
  refine ⟨z, fa, fb, hz, hfa, hfb, hza, hzb, hfa₀,
    ⟨ky ≫ edgeClass e₁, ?_⟩, ⟨kq ≫ edgeClass e₂, ?_⟩⟩
  · have h₁ := ((congrArg ((g ≫ p).app _) e₁.tgt_eq).symm.trans
      (((δ_naturality_apply (g ≫ p) 0 e₁.edge).trans (congrArg (S.δ 0) he₁)).trans
        (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)))
    exact ⟨h₁.trans eky, imageClass_comp_edge_over (g ≫ p) ky e₁ he₁ h₁ eky hky⟩
  · have h₂ := ((congrArg ((h ≫ p).app _) e₂.tgt_eq).symm.trans
      (((δ_naturality_apply (h ≫ p) 0 e₂.edge).trans (congrArg (S.δ 0) he₂)).trans
        (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)))
    exact ⟨h₂.trans ekq, imageClass_comp_edge_over (h ≫ p) kq e₂ he₂ h₂ ekq hkq⟩

end SSet.leftFibrations
