/-
Invertibility in monoidal infinity-categories is detected on the cells.
-/
import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.IntegralTransform.TotalisationConservative
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Invertibility is detected on the cells

In a `Δⁿ`-monoidal infinity-category an edge over a degenerate edge at `I` is invertible as soon
as, for every cell of `I`, it completes a square of coCartesian edges over the cell edge with an
invertible edge.  The Segal equivalence reflects invertible edges, and any two such squares on
the same edge differ by invertible edges.

## Main results

* `InfinityCat.IsEquivalence.isIso_homMk_of_map`: equivalences reflect invertible edges.
* `InfinityCat.isIso_homMk_of_squares`: invertibility does not depend on the chosen transports.
* `InfinityCat.isIso_homMk_of_pi_lift`: invertibility is detected along edges with jointly
  invertible associated functors.
* `InfinityCat.IsDeltaMonoidal.isIso_homMk_of_cells`: invertibility is detected on the cells.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff)

namespace InfinityCat

section Naturality

variable {K X : SSet.{u}} [Quasicategory X]

/-- A transformation gives commutative squares in the homotopy category of its target. -/
theorem homMk_component_square {F G : K ⟶ X} (h : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = F)
    (h₁ : ι₁ ≫ h = G) {x y : K _⦋0⦌} (e : Edge x y) :
    HomotopyCategory.homMk (component h h₀ h₁ x).toTruncated ≫
        HomotopyCategory.homMk (e.map G).toTruncated =
      HomotopyCategory.homMk (e.map F).toTruncated ≫
        HomotopyCategory.homMk (component h h₀ h₁ y).toTruncated := by
  subst h₀ h₁
  let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  have key := (homMk_square h e q).symm
  have e₁ : ∀ k : K _⦋0⦌, component h rfl rfl k = (pairEdge (Edge.id k) q).map h := fun k => by
    refine Edge.ext ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact congrArg (h.app _) (Prod.ext (const_app_one (A := (Δ[1] : SSet.{u})) k (SSet.yonedaEquiv (𝟙 _))) rfl)
  have e₂ : e.map (ι₀ ≫ h) =
      (pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h :=
    Edge.ext (congrArg (h.app (op ⦋1⦌)) (Prod.ext rfl (const_app_one
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) e.edge)))
  have e₃ : e.map (ι₁ ≫ h) =
      (pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h :=
    Edge.ext (congrArg (h.app (op ⦋1⦌)) (Prod.ext rfl (const_app_one
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) e.edge)))
  rw [e₁, e₁, e₂, e₃]
  exact key

end Naturality

/-- A map of quasicategories sends edges with invertible classes to edges of this kind. -/
theorem isIso_homMk_map {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    {x y : X _⦋0⦌} (e : Edge x y) [h : IsIso (HomotopyCategory.homMk e.toTruncated)] :
    IsIso (HomotopyCategory.homMk (e.map F).toTruncated) :=
  (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    (LocalizationExistence.isInvertibleEdge_app F ((SSet.isInvertibleEdge_iff_isIso_homMk e).2 h))

/-- An equivalence of quasicategories reflects edges with invertible classes. -/
theorem IsEquivalence.isIso_homMk_of_map {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F : X ⟶ Y} (hF : IsEquivalence F) {x y : X _⦋0⦌} (e : Edge x y)
    [IsIso (HomotopyCategory.homMk (e.map F).toTruncated)] :
    IsIso (HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨-, -, G, ⟨h, h₀, h₁, hh⟩, -⟩ := hF
  have : ∀ k, IsIso (HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated) :=
    (isInvertibleTransformation_iff h h₀ h₁).1 hh
  have : IsIso (HomotopyCategory.homMk (e.map (F ≫ G)).toTruncated) :=
    isIso_homMk_map G (e.map F)
  have sq := homMk_component_square h h₀ h₁ e
  have : IsIso (HomotopyCategory.homMk (e.map (𝟙 X)).toTruncated ≫
      HomotopyCategory.homMk (component h h₀ h₁ y).toTruncated) := by
    rw [← sq]; infer_instance
  have : IsIso (HomotopyCategory.homMk (e.map (𝟙 X)).toTruncated) :=
    IsIso.of_isIso_comp_right _ (HomotopyCategory.homMk (component h h₀ h₁ y).toTruncated)
  exact this

/-- Vertices and edges of a product of simplicial sets are given by their components. -/
theorem piSimplex_ext {α : Type} {f : α → SSet.{u}} {m : ℕ} {a b : (∏ᶜ f) _⦋m⦌}
    (h : ∀ c, (Pi.π f c).app _ a = (Pi.π f c).app _ b) : a = b := by
  apply yonedaEquiv.symm.injective
  refine Pi.hom_ext _ _ fun c => yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h c

/-- An edge of a product of quasicategories is invertible if all its components are. -/
theorem isIso_homMk_pi {α : Type} {f : α → SSet.{u}} [∀ c, Quasicategory (f c)]
    [Quasicategory (∏ᶜ f)] {x y : (∏ᶜ f) _⦋0⦌} (e : Edge x y)
    (h : ∀ c, IsIso (HomotopyCategory.homMk (e.map (Pi.π f c)).toTruncated)) :
    IsIso (HomotopyCategory.homMk e.toTruncated) := by
  let I := fun c => (SSet.nonempty_invStruct_of_isIso_homMk _ (h c)).some
  let mk : ∀ {m : ℕ}, (∀ c, (f c) _⦋m⦌) → (∏ᶜ f) _⦋m⦌ := fun a =>
    yonedaEquiv (Pi.lift fun c => yonedaEquiv.symm (a c))
  have hmk : ∀ {m : ℕ} (a : ∀ c, (f c) _⦋m⦌) (c : α), (Pi.π f c).app _ (mk a) = a c :=
    fun a c => by rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  let g : Edge y x := Edge.mk (mk fun c => (I c).inv.edge)
    (piSimplex_ext fun c => by rw [δ_naturality_apply, hmk]; exact (I c).inv.src_eq)
    (piSimplex_ext fun c => by rw [δ_naturality_apply, hmk]; exact (I c).inv.tgt_eq)
  have s : Edge.CompStruct e g (Edge.id x) := Edge.CompStruct.mk (mk fun c => (I c).homInvId.simplex)
    (piSimplex_ext fun c => by rw [δ_naturality_apply, hmk]; exact (I c).homInvId.d₂)
    (piSimplex_ext fun c => by
      rw [δ_naturality_apply, hmk]; exact ((I c).homInvId.d₀).trans (hmk (fun c => (I c).inv.edge) c).symm)
    (piSimplex_ext fun c => by
      rw [δ_naturality_apply, hmk]
      exact ((I c).homInvId.d₁).trans (σ_naturality_apply (Pi.π f c) 0 x).symm)
  have t : Edge.CompStruct g e (Edge.id y) := Edge.CompStruct.mk (mk fun c => (I c).invHomId.simplex)
    (piSimplex_ext fun c => by
      rw [δ_naturality_apply, hmk]; exact ((I c).invHomId.d₂).trans (hmk (fun c => (I c).inv.edge) c).symm)
    (piSimplex_ext fun c => by rw [δ_naturality_apply, hmk]; exact (I c).invHomId.d₀)
    (piSimplex_ext fun c => by
      rw [δ_naturality_apply, hmk]
      exact ((I c).invHomId.d₁).trans (σ_naturality_apply (Pi.π f c) 0 y).symm)
  exact (SSet.isInvertibleEdge_iff_isIso_homMk e).1 (SSet.isInvertibleEdge_of_left_right e s t)

section Squares

variable {D : Type u} [Category.{0} D]

variable {X : SSet.{u}} [Quasicategory X] {p : X ⟶ nerve D}

/-- Two coCartesian edges with one source over one edge differ by an invertible edge. -/
theorem IsCoCartesianEdge.exists_comparison {a b b₁ : X _⦋0⦌} {e : Edge a b}
    (he : IsCoCartesianEdge p e.edge) {e₁ : Edge a b₁} (he₁ : IsCoCartesianEdge p e₁.edge)
    (h : p.app _ e.edge = p.app _ e₁.edge) :
    ∃ (hb : p.app _ b₁ = p.app _ b) (s : Edge b b₁),
      arrowBelow p s = eqToHom (congrArg nerveEquiv hb.symm) ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk s.toTruncated =
        HomotopyCategory.homMk e₁.toTruncated ∧
      IsIso (HomotopyCategory.homMk s.toTruncated) := by
  obtain ⟨hy, hφ⟩ := homEquiv_comp_eqToHom (e.map p) (e₁.map p) h
  obtain ⟨s, hs, ⟨c⟩⟩ := he.exists_comp_eq e₁ _ hφ
  have hc := HomotopyCategory.homMk_comp_homMk c.toTruncated
  refine ⟨hy.symm, s, hs, hc, (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ?_⟩
  refine he.isInvertibleEdge_of_square he₁ (l := Edge.id a) rfl hy.symm ?_ hs ?_
    ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_)
  · rw [arrowBelow_id]; rfl
  · exact hc.trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (HomotopyCategory.homMk_id _).symm))
  · rw [show HomotopyCategory.homMk (Edge.id a).toTruncated = 𝟙 _ from HomotopyCategory.homMk_id _]
    infer_instance

/-- Of two squares with coCartesian sides over the same arrows and a common side, if the side
opposite to that one is invertible in one then so it is in the other. -/
theorem isIso_homMk_of_squares {a a' b b' b₀ b₀' : X _⦋0⦌} {l : Edge a a'} {e : Edge a b}
    {e₀ : Edge a b₀} {e' : Edge a' b'} {e₀' : Edge a' b₀'} {r : Edge b b'} {r₀ : Edge b₀ b₀'}
    (he : IsCoCartesianEdge p e.edge) (he₀ : IsCoCartesianEdge p e₀.edge)
    (he' : IsCoCartesianEdge p e'.edge) (he₀' : IsCoCartesianEdge p e₀'.edge)
    (hee : p.app _ e₀.edge = p.app _ e.edge) (hee' : p.app _ e₀'.edge = p.app _ e'.edge)
    {t t₀ : (nerve D) _⦋0⦌} (hr : p.app _ r.edge = (nerve D).σ 0 t)
    (hr₀ : p.app _ r₀.edge = (nerve D).σ 0 t₀)
    (hsq : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated)
    (hsq₀ : HomotopyCategory.homMk e₀.toTruncated ≫ HomotopyCategory.homMk r₀.toTruncated =
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e₀'.toTruncated)
    [IsIso (HomotopyCategory.homMk r.toTruncated)] :
    IsIso (HomotopyCategory.homMk r₀.toTruncated) := by
  obtain ⟨_, s, hs, hs', _⟩ := he₀.exists_comparison he hee
  obtain ⟨_, s', hs₁, hs₁', _⟩ := he₀'.exists_comparison he' hee'
  obtain ⟨_, hr'⟩ := arrowBelow_eq_eqToHom hr
  obtain ⟨_, hr₀'⟩ := arrowBelow_eq_eqToHom hr₀
  obtain ⟨u₁, hu₁⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk r₀.toTruncated ≫ HomotopyCategory.homMk s'.toTruncated)
  obtain ⟨u₂, hu₂⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk s.toTruncated ≫ HomotopyCategory.homMk r.toTruncated)
  obtain ⟨c₁⟩ := (TwoCells.nonempty_compStruct_iff r₀ s' u₁).2 hu₁.symm
  obtain ⟨c₂⟩ := (TwoCells.nonempty_compStruct_iff s r u₂).2 hu₂.symm
  have heq := he₀.eq_of_comp_eq (r := u₁) (r' := u₂)
    (by rw [← arrowBelow_comp c₁, ← arrowBelow_comp c₂, hr₀', hs₁, hs, hr', eqToHom_trans,
      eqToHom_trans])
    (by rw [hu₁, hu₂, reassoc_of% hsq₀, hs₁', reassoc_of% hs', hsq])
  rw [hu₁, hu₂] at heq
  have : IsIso (HomotopyCategory.homMk r₀.toTruncated ≫
      HomotopyCategory.homMk s'.toTruncated) := heq ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (HomotopyCategory.homMk s'.toTruncated)

/-- An edge over a degenerate edge is invertible if, for a family of edges of the base with
jointly invertible associated functors, it completes squares of coCartesian edges over them with
invertible edges over degenerate edges. -/
theorem isIso_homMk_of_pi_lift (hq : InnerFibration p) {ι : Type} {s : (nerve D) _⦋0⦌}
    {t : ι → (nerve D) _⦋0⦌} {φ : ∀ c, Edge s (t c)}
    {F : ∀ c, (fibre p s : SSet.{u}) ⟶ fibre p (t c)} (hF : ∀ c, IsAssociatedFunctor p (φ c) (F c))
    (heq : IsEquivalence (Pi.lift F)) {a a' : X _⦋0⦌} (l : Edge a a')
    (hl : p.app _ l.edge = (nerve D).σ 0 s)
    (h : ∀ c, ∃ (b b' : X _⦋0⦌) (e : Edge a b) (e' : Edge a' b') (r : Edge b b'),
      IsCoCartesianEdge p e.edge ∧ IsCoCartesianEdge p e'.edge ∧
      p.app _ e.edge = (φ c).edge ∧ p.app _ e'.edge = (φ c).edge ∧
      p.app _ r.edge = (nerve D).σ 0 (t c) ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
        HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated ∧
      IsIso (HomotopyCategory.homMk r.toTruncated)) :
    IsIso (HomotopyCategory.homMk l.toTruncated) := by
  let l₁ : (fibre p s : SSet.{u}) _⦋1⦌ :=
    ⟨l.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hl⟩
  let x : (fibre p s : SSet.{u}) _⦋0⦌ :=
    ⟨a, by rw [vertex_mem_fibre_iff, ← l.src_eq, δ_naturality_apply, hl]
           exact δ_comp_σ_succ_apply (0 : Fin 1) _⟩
  let y : (fibre p s : SSet.{u}) _⦋0⦌ :=
    ⟨a', by rw [vertex_mem_fibre_iff, ← l.tgt_eq, δ_naturality_apply, hl]
            exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _⟩
  let ε : Edge x y := Edge.mk l₁ (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq)
  have hP : Quasicategory (∏ᶜ fun c => (fibre p (t c) : SSet.{u})) := heq.2.1
  have hc : ∀ c, IsIso (HomotopyCategory.homMk ((ε.map (Pi.lift F)).map
      (Pi.π (fun c => (fibre p (t c) : SSet.{u})) c)).toTruncated) := by
    intro c
    obtain ⟨b, b', e, e', r, he, he', hpe, hpe', hpr, hsq, hr⟩ := h c
    obtain ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩ := hF c
    have hov : ∀ k, p.app _ (component H H₀ H₁ k).edge = (φ c).edge := fun k =>
      (SSet.yonedaEquiv_comp _ _).symm.trans
        (by rw [Category.assoc, hH]; exact component_snd_yonedaEquiv_symm _ k)
    have hmid : p.app _ (((ε.map (F c)).map (fibre p (t c)).ι)).edge = (nerve D).σ 0 (t c) := by
      rw [Edge.map_edge, ← NatTrans.comp_app_apply, fibre_ι_comp, const_app_one]
    have : IsIso (HomotopyCategory.homMk ((ε.map (F c)).map (fibre p (t c)).ι).toTruncated) :=
      isIso_homMk_of_squares (p := p) (l := l) (e := e) (e' := e') (r := r)
        (e₀ := component H H₀ H₁ x) (e₀' := component H H₀ H₁ y)
        (r₀ := (ε.map (F c)).map (fibre p (t c)).ι)
        he (hHc x) he' (hHc y) ((hov x).trans hpe.symm) ((hov y).trans hpe'.symm) hpr hmid hsq
        (homMk_component_square H H₀ H₁ ε)
    obtain ⟨f, hf, hfi⟩ := exists_invertible_fibre_edge (q := p) (s := t c)
      (f := (ε.map (F c)).map (fibre p (t c)).ι)
      ((isInvertibleEdge_iff_isIso_class _).2 this) hmid
    refine (isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' f) ?_ hfi)
    have hπ : ∀ z : (fibre p s : SSet.{u}) _⦋1⦌,
        (Pi.π (fun c => (fibre p (t c) : SSet.{u})) c).app _ ((Pi.lift F).app _ z) =
          (F c).app _ z := fun z => by
      rw [← NatTrans.comp_app_apply, Pi.lift_π]
    exact Eq.trans (Subtype.ext hf) (hπ l₁).symm
  have := isIso_homMk_pi _ hc
  have := heq.isIso_homMk_of_map ε
  exact isIso_homMk_map (fibre p s).ι ε

end Squares

section Segal

variable {n : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} n) [hp : IsDeltaMonoidal n p] [Quasicategory C]

/-- An edge over a degenerate edge at `I` is invertible if, for every cell of `I`, it completes a
square of coCartesian edges over the cell edge with an invertible edge over the corolla. -/
theorem IsDeltaMonoidal.isIso_homMk_of_cells {I : Fin n → SimplexCategory} {a a' : C _⦋0⦌}
    (l : Edge a a') (hl : p.app _ l.edge = (NDelta n).σ 0 (NDelta.pt I))
    (h : ∀ c : DeltaN.Cell I, ∃ (b b' : C _⦋0⦌) (e : Edge a b) (e' : Edge a' b') (r : Edge b b'),
      IsCoCartesianEdge p e.edge ∧ IsCoCartesianEdge p e'.edge ∧
      p.app _ e.edge = (NDelta.cellEdge I c).edge ∧ p.app _ e'.edge = (NDelta.cellEdge I c).edge ∧
      p.app _ r.edge = (NDelta n).σ 0 (NDelta.corolla n) ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
        HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated ∧
      IsIso (HomotopyCategory.homMk r.toTruncated)) :
    IsIso (HomotopyCategory.homMk l.toTruncated) := by
  obtain ⟨F, hF, heq⟩ := hp.segal I
  exact isIso_homMk_of_pi_lift hp.isCoCartesianFibration.1 hF heq l hl h

end Segal

end InfinityCat
