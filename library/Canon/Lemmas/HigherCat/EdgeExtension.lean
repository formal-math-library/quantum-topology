import Canon.Lemmas.HigherCat.EdgeFunctor
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.Links2.SharpMap
import Canon.Lemmas.SSet.LoopSpacesDiscrete
import Mathlib.CategoryTheory.Core

/-!
# Functions on edges along weak equivalences

Let `i : K ⟶ L` be a weak homotopy equivalence of simplicial sets, where `K` need not be a Kan
complex. Isomorphisms of a category at the edges of `K` that compose along triangles extend to `L`,
and morphisms between two such families on a Kan complex `L` that are natural along the edges of `K`
extend uniquely to morphisms that are natural along the edges of `L`. So functors on the fundamental
groupoids of `K` and `L` are the same, with their natural transformations.

Every edge of `L` between points of `K` is reached from constant ones along edges of `K`: the
inclusion of `K` into the pairs of its points with a path in `L` between them is a weak equivalence,
as the end points of paths are a Kan fibration.

## Main results

* `HigherCat.IsWeakEquivalence.edge_induction`: induction on the edges between points of `K`.
* `HigherCat.IsWeakEquivalence.exists_extension_isos`: the extension of isomorphisms.
* `HigherCat.IsWeakEquivalence.exists_natural_extension`, `HigherCat.IsWeakEquivalence.natural_ext`:
  the extension of natural morphisms, and its uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace HigherCat

variable {K L : SSet.{u}} {i : K ⟶ L}

/-- A simplicial set with a weak equivalence to a Kan complex includes by a weak equivalence into
the pairs of its points with a path between their images. -/
theorem IsWeakEquivalence.isWeakEquivalence_diagonal (hi : IsWeakEquivalence i)
    [SSet.KanComplex L] :
    IsWeakEquivalence (hoPullback.lift (a := 𝟙 K) (b := 𝟙 K) (f := i) (g := i) rfl) := by
  have := fibration_lift_pathSpace_ev L
  have hw : IsWeakEquivalence (lift (fst K K ≫ i) (snd K K ≫ i)) := by
    rw [show lift (fst K K ≫ i) (snd K K ≫ i) = i ▷ K ≫ L ◁ i by ext : 1 <;> simp]
    exact (hi.tensor_right K).comp (hi.tensor_left L)
  have sq : IsPullback (𝟙 (pathSpace L)) (lift (pathSpace.ev L 0) (pathSpace.ev L 1))
      (lift (pathSpace.ev L 0) (pathSpace.ev L 1)) (𝟙 (L ⊗ L)) := .of_horiz_isIso ⟨by simp⟩
  have hp : IsWeakEquivalence (hoPullback.path i i) :=
    Published2.SharpMap.isWeakEquivalence_of_isPullback
      (fun _ _ _ _ _ _ _ _ _ => Published2.SharpMap.isWeakEquivalence_vertex_of_fibration) hw sq
      (IsPullback.of_hasPullback _ _).flip
  refine hp.of_comp_right ?_
  rw [hoPullback.lift_path, Category.id_comp]
  exact hi.comp (isWeakEquivalence_pathSpace_const L)

/-- A square of points contains two triangles with the same diagonal. -/
theorem exists_triangles_of_square (H : Δ[1] ⊗ Δ[1] ⟶ L) {l r b t : Δ[1] ⟶ L}
    (hl : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = l)
    (hr : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H = r)
    (hb : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = b)
    (ht : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = t) :
    ∃ τ τ' : L _⦋2⦌, L.δ 2 τ = SSet.yonedaEquiv l ∧ L.δ 0 τ = SSet.yonedaEquiv t ∧
      L.δ 2 τ' = SSet.yonedaEquiv b ∧ L.δ 0 τ' = SSet.yonedaEquiv r ∧ L.δ 1 τ = L.δ 1 τ' := by
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have key : ∀ (i : Fin 3) (j k : Fin 2) (g : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) {c : Δ[1] ⟶ L}, g ≫ H = c →
      (Δ[1] ⊗ Δ[1] : SSet.{u}).δ i ((Δ[1] : SSet.{u}).σ j e, (Δ[1] : SSet.{u}).σ k e) =
        SSet.yonedaEquiv g →
      L.δ i (H.app (op ⦋2⦌) ((Δ[1] : SSet.{u}).σ j e, (Δ[1] : SSet.{u}).σ k e)) =
        SSet.yonedaEquiv c := by
    rintro i j k g _ rfl hg
    exact (SSet.δ_naturality_apply H i _).symm.trans
      ((congrArg (H.app (op ⦋1⦌)) hg).trans (SSet.yonedaEquiv_comp g H).symm)
  have ext : ∀ a b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌, (∀ i, a.1 i = b.1 i) → (∀ i, a.2 i = b.2 i) →
      a = b := fun a b h h' => Prod.ext (SSet.stdSimplex.ext _ _ h) (SSet.stdSimplex.ext _ _ h')
  exact ⟨_, _, key 2 1 0 _ hl (ext _ _ (by decide) (by decide)),
    key 0 1 0 _ ht (ext _ _ (by decide) (by decide)),
    key 2 0 1 _ hb (ext _ _ (by decide) (by decide)),
    key 0 0 1 _ hr (ext _ _ (by decide) (by decide)),
    (key 1 1 0 (lift (𝟙 _) (𝟙 _)) rfl (ext _ _ (by decide) (by decide))).trans
      (key 1 0 1 (lift (𝟙 _) (𝟙 _)) rfl (ext _ _ (by decide) (by decide))).symm⟩

/-- A property of the edges between points of the image of a weak equivalence. -/
theorem IsWeakEquivalence.edge_induction (hi : IsWeakEquivalence i) [SSet.KanComplex L]
    {P : K _⦋0⦌ → K _⦋0⦌ → L _⦋1⦌ → Prop} (const : ∀ x, P x x (L.σ 0 (i.app _ x)))
    (left : ∀ (e : K _⦋1⦌) (y : K _⦋0⦌) (t : L _⦋2⦌), L.δ 2 t = i.app _ e →
      (P (K.δ 0 e) y (L.δ 0 t) ↔ P (K.δ 1 e) y (L.δ 1 t)))
    (right : ∀ (x : K _⦋0⦌) (f : K _⦋1⦌) (t : L _⦋2⦌), L.δ 0 t = i.app _ f →
      (P x (K.δ 1 f) (L.δ 2 t) ↔ P x (K.δ 0 f) (L.δ 1 t)))
    {x y : K _⦋0⦌} {p : L _⦋1⦌} (h₀ : L.δ 1 p = i.app _ x) (h₁ : L.δ 0 p = i.app _ y) :
    P x y p := by
  let M := hoPullback i i
  let path : M _⦋0⦌ → L _⦋1⦌ := fun z => SSet.yonedaEquiv
    (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      MonoidalClosed.uncurry (SSet.const z ≫ hoPullback.path i i))
  have hpath : ∀ {z : M _⦋0⦌} {γ : Δ[1] ⟶ L}, SSet.const z ≫ hoPullback.path i i =
      pathSpace.ofHom γ → path z = SSet.yonedaEquiv γ := fun {z γ} h => by
    simp only [path, h, pathSpace.ofHom, MonoidalClosed.uncurry_curry, lift_fst_assoc,
      Category.id_comp]
  let Q : M _⦋0⦌ → Prop := fun z => P ((hoPullback.fst i i).app _ z)
    ((hoPullback.snd i i).app _ z) (path z)
  have hQ : ∀ z z' : M _⦋0⦌, M.Edge z z' → (Q z ↔ Q z') := fun z z' E => by
    obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (SSet.const z ≫ hoPullback.path i i)
    obtain ⟨γ', hγ'⟩ := pathSpace.exists_ofHom_eq (SSet.const z' ≫ hoPullback.path i i)
    let E' : Δ[1] ⟶ M := SSet.yonedaEquiv.symm E.edge
    have b := (pathSpace.comp_ev (E' ≫ hoPullback.path i i) 0).symm
    have t := (pathSpace.comp_ev (E' ≫ hoPullback.path i i) 1).symm
    rw [Category.assoc, ← hoPullback.condition₀] at b
    rw [Category.assoc, ← hoPullback.condition₁] at t
    have l := lift_id_const_comp_uncurry (P := E' ≫ hoPullback.path i i) (i := 0) (γ := γ) (by
      rw [← Category.assoc, intervalVertex_zero_comp_edge, hγ])
    have r := lift_id_const_comp_uncurry (P := E' ≫ hoPullback.path i i) (i := 1) (γ := γ') (by
      rw [← Category.assoc, intervalVertex_one_comp_edge, hγ'])
    obtain ⟨τ, τ', h₁, h₂, h₃, h₄, h₅⟩ := exists_triangles_of_square
      (MonoidalClosed.uncurry (E' ≫ hoPullback.path i i)) l r b t
    have e : ∀ (φ : M ⟶ K), SSet.yonedaEquiv (E' ≫ φ ≫ i) = i.app _ (φ.app _ E.edge) := fun φ => by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hs : ∀ φ : M ⟶ K, K.δ 1 (φ.app _ E.edge) = φ.app _ z := fun φ =>
      (SSet.δ_naturality_apply φ 1 _).symm.trans (congrArg _ E.src_eq)
    have ht : ∀ φ : M ⟶ K, K.δ 0 (φ.app _ E.edge) = φ.app _ z' := fun φ =>
      (SSet.δ_naturality_apply φ 0 _).symm.trans (congrArg _ E.tgt_eq)
    have k₁ := right ((hoPullback.fst i i).app _ z) ((hoPullback.snd i i).app _ E.edge) τ
      (h₂.trans (e _))
    have k₂ := left ((hoPullback.fst i i).app _ E.edge) ((hoPullback.snd i i).app _ z') τ'
      (h₃.trans (e _))
    rw [hs, ht, h₁, ← hpath hγ.symm] at k₁
    rw [hs, ht, h₄, ← hpath hγ'.symm, ← h₅] at k₂
    exact k₁.trans k₂.symm
  let q : SSet.Edge (i.app _ x) (i.app _ y) := SSet.Edge.mk p h₀ h₁
  let z : M _⦋0⦌ := SSet.yonedaEquiv (hoPullback.mk (SSet.const x) (SSet.const y)
    (pathSpace.ofHom (SSet.yonedaEquiv.symm p))
    (by rw [SSet.const_comp, pathSpace.ofHom_ev]; exact (intervalVertex_zero_comp_edge q).symm)
    (by rw [SSet.const_comp, pathSpace.ofHom_ev]; exact (intervalVertex_one_comp_edge q).symm))
  obtain ⟨c, hc⟩ := hi.isWeakEquivalence_diagonal.bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
  have key : Q ((hoPullback.lift (a := 𝟙 K) (b := 𝟙 K) (f := i) (g := i) rfl).app _ u) ↔ Q z :=
    iff_of_eq (congrArg (SSet.π₀.lift Q fun _ _ e => propext (hQ _ _ e)) hc)
  have hu : Q ((hoPullback.lift (a := 𝟙 K) (b := 𝟙 K) (f := i) (g := i) rfl).app _ u) := by
    have hf : (hoPullback.fst i i).app _ ((hoPullback.lift (a := 𝟙 K) (b := 𝟙 K) (f := i) (g := i)
        rfl).app _ u) = u :=
      congrArg (fun φ : K ⟶ K => φ.app _ u) (hoPullback.lift_fst _)
    have hs : (hoPullback.snd i i).app _ ((hoPullback.lift (a := 𝟙 K) (b := 𝟙 K) (f := i) (g := i)
        rfl).app _ u) = u :=
      congrArg (fun φ : K ⟶ K => φ.app _ u) (hoPullback.lift_snd _)
    have hp := hpath (z := (hoPullback.lift (a := 𝟙 K) (b := 𝟙 K) (f := i) (g := i) rfl).app _ u)
      (γ := SSet.const (i.app _ u)) (by
        rw [← SSet.const_comp, Category.assoc, hoPullback.lift_path, Category.id_comp,
          ← Category.assoc, SSet.const_comp]
        exact pathSpace.const_comp_const _)
    have hc : SSet.yonedaEquiv (SSet.const (i.app _ u) : Δ[1] ⟶ L) = L.σ 0 (i.app _ u) :=
      congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => L.map θ.op (i.app _ u)) (Subsingleton.elim _ _)
    have h := const u
    rw [← hc, ← hp] at h
    change P _ _ _
    rwa [hf, hs]
  have hz : P _ _ _ := key.1 hu
  have hzp := hpath (z := z) (γ := SSet.yonedaEquiv.symm p) (by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, hoPullback.mk_path])
  have hx : (hoPullback.fst i i).app _ z = x := (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans (SSet.yonedaEquiv_const x))
  have hy : (hoPullback.snd i i).app _ z = y := (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_snd ..)).trans (SSet.yonedaEquiv_const y))
  rwa [hx, hy, hzp, Equiv.apply_symm_apply] at hz

section Natural

variable {D : Type*} [Category D] {F G : L _⦋0⦌ → D}
  {f : ∀ {a b : L _⦋0⦌}, L.Edge a b → (F a ≅ F b)} {g : ∀ {a b : L _⦋0⦌}, L.Edge a b → (G a ≅ G b)}

/-- Every point of a Kan complex is joined to the image of a weak equivalence. -/
theorem IsWeakEquivalence.exists_edge (hi : IsWeakEquivalence i) [SSet.KanComplex L] (a : L _⦋0⦌) :
    ∃ b, Nonempty (L.Edge (i.app _ b) a) := by
  obtain ⟨c, hc⟩ := hi.bijective_mapπ₀.2 (SSet.π₀.mk a)
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨b, SSet.nonempty_edge_of_π₀_eq hc⟩

/-- Morphisms that are natural along the edges of a Kan complex are determined on the image of a
weak equivalence. -/
theorem IsWeakEquivalence.natural_ext (hi : IsWeakEquivalence i) [SSet.KanComplex L]
    {α β : ∀ a, F a ⟶ G a} (hα : ∀ {a b} (e : L.Edge a b), (f e).hom ≫ α b = α a ≫ (g e).hom)
    (hβ : ∀ {a b} (e : L.Edge a b), (f e).hom ≫ β b = β a ≫ (g e).hom)
    (h : ∀ b, α (i.app _ b) = β (i.app _ b)) : α = β := by
  funext a
  obtain ⟨b, ⟨e⟩⟩ := hi.exists_edge a
  rw [← cancel_epi (f e).hom, hα, hβ, h]

/-- Morphisms that are natural along the edges of a simplicial set extend along a weak equivalence
to a Kan complex. -/
theorem IsWeakEquivalence.exists_natural_extension (hi : IsWeakEquivalence i) [SSet.KanComplex L]
    (hf : ∀ {a b c : L _⦋0⦌} {e : L.Edge a b} {e' : L.Edge b c} {e'' : L.Edge a c},
      e.CompStruct e' e'' → (f e).hom ≫ (f e').hom = (f e'').hom)
    (hg : ∀ {a b c : L _⦋0⦌} {e : L.Edge a b} {e' : L.Edge b c} {e'' : L.Edge a c},
      e.CompStruct e' e'' → (g e).hom ≫ (g e').hom = (g e'').hom)
    (m : ∀ b, F (i.app _ b) ⟶ G (i.app _ b))
    (hm : ∀ {b b'} (e : K.Edge b b'), (f (e.map i)).hom ≫ m b' = m b ≫ (g (e.map i)).hom) :
    ∃ α : ∀ a, F a ⟶ G a, (∀ b, α (i.app _ b) = m b) ∧
      ∀ {a b} (e : L.Edge a b), (f e).hom ≫ α b = α a ≫ (g e).hom := by
  have hf₁ : ∀ a, (f (SSet.Edge.id a)).hom = 𝟙 _ := fun a => by
    have h := hf (SSet.Edge.CompStruct.idCompId a)
    rwa [← cancel_epi (f (SSet.Edge.id a)).hom, Category.comp_id]
  have hg₁ : ∀ a, (g (SSet.Edge.id a)).hom = 𝟙 _ := fun a => by
    have h := hg (SSet.Edge.CompStruct.idCompId a)
    rwa [← cancel_epi (g (SSet.Edge.id a)).hom, Category.comp_id]
  have left : ∀ {b b' c} (e : K.Edge b b') {γ' : L.Edge (i.app _ b') (i.app _ c)}
      {γ : L.Edge (i.app _ b) (i.app _ c)}, (e.map i).CompStruct γ' γ →
      ((f γ').hom ≫ m c = m b' ≫ (g γ').hom ↔ (f γ).hom ≫ m c = m b ≫ (g γ).hom) :=
    fun {b b' c} e {γ' γ} t => by
      rw [← hf t, ← hg t, ← Category.assoc (m b), ← hm, Category.assoc, Category.assoc,
        cancel_epi]
  have right : ∀ {b b' c} (e : K.Edge b' c) {γ' : L.Edge (i.app _ b) (i.app _ b')}
      {γ : L.Edge (i.app _ b) (i.app _ c)}, γ'.CompStruct (e.map i) γ →
      ((f γ').hom ≫ m b' = m b ≫ (g γ').hom ↔ (f γ).hom ≫ m c = m b ≫ (g γ).hom) :=
    fun {b b' c} e {γ' γ} t => by
      rw [← hf t, ← hg t, Category.assoc, hm, ← Category.assoc, ← Category.assoc, cancel_mono]
  have nat : ∀ (e : K _⦋1⦌) (j : Fin 2), L.δ j (i.app _ e) = i.app _ (K.δ j e) := fun e j =>
    (SSet.δ_naturality_apply i j e).symm
  have d₀₁ : ∀ t : L _⦋2⦌, L.δ 0 (L.δ 0 t) = L.δ 0 (L.δ 1 t) := SSet.δ_comp_δ_self_apply (i := 0)
  have d₀₂ : ∀ t : L _⦋2⦌, L.δ 0 (L.δ 2 t) = L.δ 1 (L.δ 0 t) :=
    SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide)
  have d₁₂ : ∀ t : L _⦋2⦌, L.δ 1 (L.δ 1 t) = L.δ 1 (L.δ 2 t) := SSet.δ_comp_δ_self_apply (i := 1)
  have key : ∀ {b b'} (e : L.Edge (i.app _ b) (i.app _ b')),
      (f e).hom ≫ m b' = m b ≫ (g e).hom := fun {b b'} e => by
    refine hi.edge_induction (P := fun b b' p => ∀ h₀ h₁, (f (SSet.Edge.mk p h₀ h₁)).hom ≫ m b' =
      m b ≫ (g (SSet.Edge.mk p h₀ h₁)).hom) (fun x h₀ h₁ => ?_) (fun e y t ht => ?_)
      (fun x e t ht => ?_) e.src_eq e.tgt_eq e.src_eq e.tgt_eq
    · exact (congrArg (· ≫ m x) (hf₁ (i.app _ x))).trans ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans (congrArg (m x ≫ ·) (hg₁ (i.app _ x)).symm)))
    · refine ⟨fun h h₀ h₁ => (left (SSet.Edge.mk' e) (.mk t ht rfl rfl)).1
        (h ((d₀₂ t).symm.trans (ht ▸ nat e 0)) ((d₀₁ t).trans h₁)), fun h h₀ h₁ =>
        (left (SSet.Edge.mk' e) (.mk t ht rfl rfl)).2
          (h ((d₁₂ t).trans (ht ▸ nat e 1)) ((d₀₁ t).symm.trans h₁))⟩
    · refine ⟨fun h h₀ h₁ => (right (SSet.Edge.mk' e) (.mk t rfl ht rfl)).1
        (h ((d₁₂ t).symm.trans h₀) ((d₀₂ t).trans (ht ▸ nat e 1))), fun h h₀ h₁ =>
        (right (SSet.Edge.mk' e) (.mk t rfl ht rfl)).2
          (h ((d₁₂ t).trans h₀) ((d₀₁ t).symm.trans (ht ▸ nat e 0)))⟩
  choose b ε using fun a => hi.exists_edge a
  have ε := fun a => (ε a).some
  let α : ∀ a, F a ⟶ G a := fun a => (f (ε a)).inv ≫ m (b a) ≫ (g (ε a)).hom
  have hα : ∀ {a c} (e : L.Edge (i.app _ c) a), (f e).hom ≫ α a = m c ≫ (g e).hom := by
    intro a c e
    obtain ⟨h, -, ⟨t⟩, -⟩ := InfinityCat.isInvertibleEdge_of_kanComplex (ε a)
    obtain ⟨⟨γ, t'⟩⟩ := SSet.quasicategory₂_truncation.fill21 e.toTruncated h.toTruncated
    have k := key (.ofTruncated γ)
    have h₁ : (f e).hom ≫ (f h).hom = (f (.ofTruncated γ)).hom := hf (.ofTruncated t')
    have h₂ : (g e).hom ≫ (g h).hom = (g (.ofTruncated γ)).hom := hg (.ofTruncated t')
    have h₃ : (f h).hom = (f (ε a)).inv := by
      rw [← cancel_epi (f (ε a)).hom, hf t, hf₁, Iso.hom_inv_id]
    have h₄ : (g h).hom = (g (ε a)).inv := by
      rw [← cancel_epi (g (ε a)).hom, hg t, hg₁, Iso.hom_inv_id]
    rw [← h₁, ← h₂, h₃, h₄, ← Category.assoc (m c), Iso.eq_comp_inv] at k
    simpa only [α, Category.assoc] using k
  refine ⟨α, fun c => ?_, fun {a a'} e => ?_⟩
  · have h := hα (SSet.Edge.id (i.app _ c))
    rwa [hf₁, hg₁, Category.id_comp, Category.comp_id] at h
  · obtain ⟨⟨e', t⟩⟩ := SSet.quasicategory₂_truncation.fill21 (ε a).toTruncated e.toTruncated
    have h := hα (.ofTruncated e')
    have h₁ : (f (ε a)).hom ≫ (f e).hom = (f (.ofTruncated e')).hom := hf (.ofTruncated t)
    have h₂ : (g (ε a)).hom ≫ (g e).hom = (g (.ofTruncated e')).hom := hg (.ofTruncated t)
    rw [← h₁, ← h₂, ← Category.assoc (m _), ← hα, Category.assoc, Category.assoc, cancel_epi] at h
    exact h

end Natural

/-! ### Extension of isomorphisms -/

/-- The morphism of an edge of a nerve, with other names for its ends. -/
theorem nerve_homEquiv_congr {C : Type u} [SmallCategory C] {a b a' b' : (nerve C) _⦋0⦌}
    (ha : a = a') (hb : b = b') (e : (nerve C).Edge a b) (e' : (nerve C).Edge a' b')
    (h : e.edge = e'.edge) : nerve.homEquiv e = eqToHom (congrArg nerveEquiv ha) ≫
      nerve.homEquiv e' ≫ eqToHom (congrArg nerveEquiv hb).symm := by
  subst ha hb
  obtain rfl : e = e' := SSet.Edge.ext h
  simp

/-- Isomorphisms at the edges of a simplicial set extend along a weak equivalence. -/
theorem IsWeakEquivalence.exists_extension_isos (hi : IsWeakEquivalence i) {D : Type u}
    [SmallCategory D] {obj : K _⦋0⦌ → D}
    (map : ∀ {x y : K _⦋0⦌}, K.Edge x y → (obj x ≅ obj y))
    (map_comp : ∀ {x y z : K _⦋0⦌} {e : K.Edge x y} {e' : K.Edge y z} {e'' : K.Edge x z},
      e.CompStruct e' e'' → (map e).hom ≫ (map e').hom = (map e'').hom) :
    ∃ (obj' : L _⦋0⦌ → D) (map' : ∀ {x y : L _⦋0⦌}, L.Edge x y → (obj' x ≅ obj' y))
      (h : ∀ x, obj' (i.app _ x) ≅ obj x),
      (∀ {x y z : L _⦋0⦌} {e : L.Edge x y} {e' : L.Edge y z} {e'' : L.Edge x z},
        e.CompStruct e' e'' → (map' e).hom ≫ (map' e').hom = (map' e'').hom) ∧
      ∀ {x y : K _⦋0⦌} (e : K.Edge x y),
        (map' (e.map i)).hom ≫ (h y).hom = (h x).hom ≫ (map e).hom := by
  have map_id : ∀ x : K _⦋0⦌, (map (SSet.Edge.id x)).hom = 𝟙 (obj x) := fun x => by
    have h := map_comp (SSet.Edge.CompStruct.idCompId x)
    rwa [← cancel_epi (map (SSet.Edge.id x)).hom, Category.comp_id]
  let cm : ∀ {x y : K _⦋0⦌}, K.Edge x y → ((Core.mk (obj x) : Core D) ⟶ Core.mk (obj y)) :=
    fun e => CoreHom.mk (map e)
  have mc : ∀ {x y z : K _⦋0⦌} {e : K.Edge x y} {e' : K.Edge y z} {e'' : K.Edge x z},
      e.CompStruct e' e'' → cm e ≫ cm e' = cm e'' := fun h => Core.hom_ext (map_comp h)
  let t : K ⟶ nerve (Core D) := InfinityCat.nerveLift.{u, u} (fun x => Core.mk (obj x)) cm
    (fun x => Core.hom_ext (map_id x)) mc
  have := kanComplex_nerve_of_groupoid (Core D)
  obtain ⟨c, hc⟩ := (hi (nerve (Core D))).2 (HomotopyClass.mk t)
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨α, hα⟩ := exists_iso_of_homotopyClass_mk_eq.{u, u} (φ := i ≫ g) (ψ := t) hc
  have ht : ∀ x, nerveEquiv (t.app _ x) = Core.mk (obj x) := fun x =>
    (congrArg nerveEquiv (InfinityCat.nerveLift_app_zero.{u, u} (A := K) _ _ _ mc x)).trans
      (Equiv.apply_symm_apply _ _)
  refine ⟨fun z => (nerveEquiv (g.app _ z)).of, fun e => (nerve.homEquiv (e.map g)).iso,
    fun x => (α x ≪≫ eqToIso (ht x)).hom.iso, fun h => ?_, fun {x y} e => ?_⟩
  · exact congrArg (fun f : CoreHom _ _ => f.iso.hom) (nerve.homEquiv_comp (h.map g))
  · have h₁ := hα x y e
    have h₂ := nerve_homEquiv_congr (InfinityCat.nerveLift_app_zero.{u, u} (A := K) _ _ _ mc x)
      (InfinityCat.nerveLift_app_zero.{u, u} (A := K) _ _ _ mc y) (e.map t) (nerve.edgeMk (cm e))
      (InfinityCat.nerveLift_app_edge.{u, u} (A := K) _ _ _ mc e)
    rw [nerve.homEquiv_edgeMk] at h₂
    have h₃ : nerve.homEquiv (e.map (i ≫ g)) ≫ (α y ≪≫ eqToIso (ht y)).hom =
        (α x ≪≫ eqToIso (ht x)).hom ≫ cm e := by
      rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h₁, h₂, Category.assoc, Category.assoc,
        Category.assoc]
      exact congrArg (fun f => (α x).hom ≫ eqToHom _ ≫ f) ((Category.assoc _ _ _).trans
        ((congrArg (cm e ≫ ·) (eqToHom_trans _ (ht y))).trans (Category.comp_id _)))
    exact congrArg (fun f : CoreHom _ _ => f.iso.hom) h₃

end HigherCat
