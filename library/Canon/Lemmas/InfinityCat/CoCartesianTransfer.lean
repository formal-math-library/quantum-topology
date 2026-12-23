import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Transfer of coCartesian edges along equivalences over the nerve of a category

CoCartesian edges over the nerve of a category do not change when the map to the nerve is
replaced by a naturally isomorphic one, and an equivalence that commutes with the maps to the
nerve up to natural isomorphism preserves them (the invariance of Lurie, *Higher topos theory*,
Proposition 2.4.1.3).

## Main results

* `InfinityCat.exists_cylinder_of_natural`: a natural family of morphisms is a cylinder.
* `InfinityCat.IsEquivalence.isCoCartesianEdge_app`: preservation by equivalences.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section Cylinder

variable {D : Type (max v w)} [Category.{v} D] {X : SSet.{max v w}}

/-- A family of morphisms natural along the edges gives a cylinder between two maps to a nerve. -/
theorem exists_cylinder_of_natural (p q : X ⟶ nerve D)
    (θ : ∀ x : X _⦋0⦌, nerveEquiv (p.app _ x) ⟶ nerveEquiv (q.app _ x))
    (hθ : ∀ {x y : X _⦋0⦌} (e : Edge x y),
      nerve.homEquiv (e.map p) ≫ θ y = θ x ≫ nerve.homEquiv (e.map q)) :
    ∃ H : X ⊗ Δ[1] ⟶ nerve D, ∃ (h₀ : ι₀ ≫ H = p) (h₁ : ι₁ ≫ H = q),
      ∀ x, nerve.homEquiv (componentEdge H h₀ h₁ x) = θ x := by
  let L : X ⟶ nerve (Arrow D) := nerveLift (E := Arrow D) (fun x => Arrow.mk (θ x))
    (fun {x y} e => Arrow.homMk (nerve.homEquiv (e.map p)) (nerve.homEquiv (e.map q)) (hθ e))
    (fun x => Arrow.hom_ext _ _
      ((congrArg nerve.homEquiv (Edge.map_id x p)).trans (nerve.homEquiv_id _))
      ((congrArg nerve.homEquiv (Edge.map_id x q)).trans (nerve.homEquiv_id _)))
    fun h => Arrow.hom_ext _ _ (nerve.homEquiv_comp (h.map p)) (nerve.homEquiv_comp (h.map q))
  have hmk : ∀ (r : X ⟶ nerve D) {x y : X _⦋0⦌} (e : Edge x y),
      ComposableArrows.mk₁ (nerve.homEquiv (e.map r)) = r.app _ e.edge :=
    fun r _ _ e => (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
  have hL : L ≫ nerveMap Arrow.leftFunc = p ∧ L ≫ nerveMap Arrow.rightFunc = q := by
    constructor <;>
    · refine hom_ext_of_app_one fun z => ?_
      refine Eq.trans ?_ (hmk _ (Edge.mk z rfl rfl))
      show (nerveMap _).app _ (L.app _ (Edge.mk z rfl rfl).edge) = _
      rw [nerveLift_app_edge]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨(L ▷ Δ[1]) ≫ nerveHomotopy Arrow.leftToRight, ?_, ?_, fun x => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, hL.1]
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, hL.2]
  · apply nerve.homEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine Edge.ext ?_
    show (nerveHomotopy Arrow.leftToRight).app _ (L.app _ (X.σ 0 x), _) =
      ComposableArrows.mk₁ (θ x)
    rw [σ_naturality_apply]
    refine (component_eq_app_σ _ _).symm.trans ?_
    rw [show L.app _ x = nerveEquiv.symm (Arrow.mk (θ x)) from nerveLift_app_zero _ _ _ _ x]
    exact component_nerveHomotopy Arrow.leftToRight (Arrow.mk (θ x))

end Cylinder

variable {D : Type w} [Category.{v} D] {X : SSet.{max w v}}

/-- A triangle of a nerve with invertible first edge is determined by that edge and the long
one. -/
theorem eq_of_δ_two_of_δ_one {s s' : (nerve D : SSet.{max w v}) _⦋2⦌}
    (h₂ : (nerve D).δ 2 s = (nerve D).δ 2 s') (h₁ : (nerve D).δ 1 s = (nerve D).δ 1 s')
    (hi : IsIso (ComposableArrows.hom (C := D) ((nerve D).δ 2 s))) :
    (nerve D).δ 0 s = (nerve D).δ 0 s' := by
  obtain ⟨x₀, x₁, x₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective (C := D) s
  obtain ⟨y₀, y₁, y₂, f', g', rfl⟩ := ComposableArrows.mk₂_surjective (C := D) s'
  rw [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h₂
  rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at h₁
  rw [nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq]
  obtain ⟨rfl, rfl, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 h₂
  obtain ⟨e₀, rfl, hfg⟩ := (mk₁_eq_mk₁_iff _ _).1 h₁
  obtain rfl : f = f' := by simpa using hf
  rw [nerve.δ₂_mk₂_eq] at hi
  have : IsIso f := hi
  have hg : f ≫ g = f ≫ g' := by simpa using hfg
  rw [(cancel_epi f).1 hg]

/-- Two cylinders to a nerve with the same start and the same invertible components are equal. -/
theorem cylinder_hom_ext_of_isIso {H H' : X ⊗ Δ[1] ⟶ nerve D} (h₀ : ι₀ ≫ H = ι₀ ≫ H')
    (hc : ∀ x, (homotopyEdge H x).edge = (homotopyEdge H' x).edge)
    (hi : ∀ x, IsIso (ComposableArrows.hom (C := D) (homotopyEdge H x).edge)) : H = H' := by
  refine cylinder_hom_ext h₀ (hom_ext_of_app_one fun z => ?_) hc
  let e : Edge (X.δ 1 z) (X.δ 0 z) := Edge.mk z rfl rfl
  have hd : (homotopyDiagonal H e).edge = (homotopyDiagonal H' e).edge := by
    rw [← (homotopyUpper H e).d₁, ← (homotopyUpper H' e).d₁]
    refine congrArg ((nerve D).δ 1) (eq_of_δ_two_of_δ_zero ?_ ?_)
    · rw [(homotopyUpper H e).d₂, (homotopyUpper H' e).d₂]
      exact congrArg (fun φ : X ⟶ nerve D => φ.app _ e.edge) h₀
    · rw [(homotopyUpper H e).d₀, (homotopyUpper H' e).d₀]
      exact hc _
  have h := eq_of_δ_two_of_δ_one (s := (homotopyLower H e).simplex)
    (s' := (homotopyLower H' e).simplex)
    (by rw [(homotopyLower H e).d₂, (homotopyLower H' e).d₂]; exact hc _)
    (by rw [(homotopyLower H e).d₁, (homotopyLower H' e).d₁]; exact hd) (by rw [(homotopyLower H e).d₂]; exact hi _)
  rwa [(homotopyLower H e).d₀, (homotopyLower H' e).d₀] at h

variable {p q : X ⟶ nerve D}

/-- Horns with a given first edge that lift for the start of an invertible cylinder lift for
its end. -/
theorem LiftsInitialHorn.of_cylinder (H : X ⊗ Δ[1] ⟶ nerve D) (h₀ : ι₀ ≫ H = p)
    (h₁ : ι₁ ≫ H = q) (hi : ∀ x, IsIso (ComposableArrows.hom (C := D) (homotopyEdge H x).edge))
    {n : ℕ} {e : X _⦋1⦌} (he : LiftsInitialHorn p n e) : LiftsInitialHorn q n e := by
  intro σ₀ τ hσ hσe
  obtain ⟨K, hKA, hK₁⟩ := exists_cylinder_extension Λ[n + 2, 0]
    (fun b => by rw [horn_obj_eq_univ _ _ (by omega)]; trivial) ((σ₀ ▷ Δ[1]) ≫ H) τ
    (by rw [ι₁_comp_assoc, h₁, hσ]) fun d b _ _ => by
      let a : (Λ[n + 2, 0] : SSet.{max w v}) _⦋0⦌ :=
        ⟨(Δ[n + 2] : SSet.{max w v}).map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last _)).op b,
          by rw [horn_obj_eq_univ _ _ (by omega)]; trivial⟩
      have hia : IsIso (nerve.homEquiv (homotopyEdge H (σ₀.app _ a))) := by
        have := hi (σ₀.app _ a)
        show IsIso (eqToHom _ ≫ ComposableArrows.hom (C := D) _ ≫ eqToHom _)
        infer_instance
      obtain ⟨I⟩ := ((InfinityCat.isInvertibleEdge_iff_isIso_homEquiv
        (homotopyEdge H (σ₀.app _ a))).2 hia).nonempty_invStruct
      refine ⟨I.ofEq ?_⟩
      rw [lift_whiskerRight_assoc]
      exact (component_eq_app_σ H _).symm.trans
        (congrArg (fun m => SSet.yonedaEquiv (CartesianMonoidalCategory.lift m (𝟙 Δ[1]) ≫ H))
          (SSet.const_comp _ _).symm)
  obtain ⟨σ, hσσ, hσp⟩ := he σ₀ (ι₀ ≫ K) (by
    have := congrArg (ι₀ ≫ ·) hKA
    rw [ι₀_comp_assoc, ι₀_comp_assoc, h₀] at this
    exact this.symm) hσe
  have hσK : (σ ▷ Δ[1]) ≫ H = K := by
    refine cylinder_hom_ext_of_isIso (by rw [ι₀_comp_assoc, h₀, hσp]) (fun v => ?_)
      fun v => by
        have := hi (σ.app _ v)
        show IsIso (ComposableArrows.hom (C := D) (H.app _ (σ.app _ ((Δ[n + 2] : SSet.{max w v}).σ 0 v),
          SSet.yonedaEquiv (𝟙 Δ[1]))))
        rw [σ_naturality_apply]
        exact this
    let v' : (Λ[n + 2, 0] : SSet.{max w v}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_eq_univ _ _ (by omega)]; trivial⟩
    have e₁ : ((Λ[n + 2, 0].ι ≫ σ) ▷ Δ[1]) ≫ H = (Λ[n + 2, 0].ι ▷ Δ[1]) ≫ K := by
      rw [hσσ, hKA]
    exact congrArg (fun φ : (Λ[n + 2, 0] : SSet.{max w v}) ⊗ Δ[1] ⟶ nerve D =>
      (homotopyEdge φ v').edge) e₁
  refine ⟨σ, hσσ, ?_⟩
  rw [← hK₁, ← hσK, ι₁_comp_assoc, h₁]

section Equivalence

variable {D : Type (max v w)} [Category.{v} D] {X X' : SSet.{max v w}}

/-- The morphism of an invertible component is an isomorphism. -/
theorem isIso_hom_of_isIso_homEquiv {x y : (nerve D : SSet.{max v w}) _⦋0⦌}
    (e : (nerve D).Edge x y) (h : IsIso (nerve.homEquiv e)) :
    IsIso (ComposableArrows.hom (C := D) e.edge) :=
  (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 h)

/-- An equivalence that commutes with the maps to the nerve of a category up to natural
isomorphism preserves the lifting of horns with a given first edge. -/
theorem IsEquivalence.liftsInitialHorn_app {T : X' ⟶ X} (hT : IsEquivalence T)
    {p : X ⟶ nerve D} {p' : X' ⟶ nerve D}
    (θ : ∀ x, nerveEquiv (p'.app _ x) ≅ nerveEquiv (p.app _ (T.app _ x)))
    (hθ : ∀ {x y : X' _⦋0⦌} (e : Edge x y), nerve.homEquiv (e.map p') ≫ (θ y).hom =
      (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ p)))
    {n : ℕ} {e : X' _⦋1⦌} (he : LiftsInitialHorn p' n e) :
    LiftsInitialHorn p n (T.app _ e) := by
  obtain ⟨Z, a, b, i, ha, hb, hia, hib⟩ := hT.exists_trivialFibrations
  obtain ⟨hX', hX, -⟩ := id hT
  have : Quasicategory Z := SSet.quasicategory_of_trivialFibrations ha
  obtain ⟨-, -, G, ⟨K, hK₀, hK₁, hK⟩, -⟩ := isEquivalence_of_trivialFibration a fun n =>
    ha _ (MorphismProperty.monomorphisms.infer_property _)
  -- the unit gives a natural isomorphism from the image of the section to the map along `b`
  let k : ∀ z, nerveEquiv ((b ≫ p).app _ z) ⟶ nerveEquiv ((a ≫ G ≫ b ≫ p).app _ z) := fun z =>
    nerve.homEquiv (componentEdge (K ≫ b ≫ p) (q₀ := b ≫ p) (q₁ := a ≫ G ≫ b ≫ p)
      (by rw [← Category.assoc, hK₀, Category.id_comp])
      (by rw [← Category.assoc, hK₁, Category.assoc]) z)
  have hk : ∀ {z z' : Z _⦋0⦌} (d : Edge z z'), nerve.homEquiv (d.map (b ≫ p)) ≫ k z' =
      k z ≫ nerve.homEquiv (d.map (a ≫ G ≫ b ≫ p)) := fun d =>
    homEquiv_map_comp_componentEdge _ _ _ d
  have hki : ∀ z, IsIso (k z) := fun z => by
    refine (InfinityCat.isInvertibleEdge_iff_isIso_homEquiv _).1
      (isInvertibleEdge_of_edge_eq (f := (Edge.mk' (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ K))).map (b ≫ p)) ?_
        ((hK z).map _))
    exact congrArg ((b ≫ p).app _) (component_eq_app_σ K z)
  have haa : ∀ z : Z _⦋0⦌, a.app _ (i.app _ (a.app _ z)) = a.app _ z := fun z =>
    congrArg (fun φ : X' ⟶ X' => φ.app _ (a.app _ z)) hia
  have hbb : ∀ x : X' _⦋0⦌, b.app _ (i.app _ x) = T.app _ x := fun x =>
    congrArg (fun φ : X' ⟶ X => φ.app _ x) hib
  have hG : ∀ z : Z _⦋0⦌, (a ≫ G ≫ b ≫ p).app _ (i.app _ (a.app _ z)) = (a ≫ G ≫ b ≫ p).app _ z :=
    fun z => congrArg ((G ≫ b ≫ p).app _) (haa z)
  -- the natural isomorphism between the two maps on the span
  let φ : ∀ z, nerveEquiv ((a ≫ p').app _ z) ⟶ nerveEquiv ((b ≫ p).app _ z) := fun z =>
    (θ (a.app _ z)).hom ≫ eqToHom (congrArg (fun x => nerveEquiv (p.app _ x))
      (hbb (a.app _ z)).symm) ≫ k (i.app _ (a.app _ z)) ≫
        eqToHom (congrArg nerveEquiv (hG z)) ≫ inv (k z)
  have hcomp : ∀ (f : Z ⟶ nerve D) {z z' : Z _⦋0⦌} (d d' : Edge z z'), d.edge = d'.edge →
      nerve.homEquiv (d.map f) = nerve.homEquiv (d'.map f) := fun f _ _ d d' h => by
    rw [Edge.ext h]
  have hconj : ∀ {x y x' y' : (nerve D : SSet.{max v w}) _⦋0⦌} (d : (nerve D).Edge x y)
      (d' : (nerve D).Edge x' y') (hx : x' = x) (hy : y' = y), d.edge = d'.edge →
      eqToHom (congrArg nerveEquiv hx) ≫ nerve.homEquiv d =
        nerve.homEquiv d' ≫ eqToHom (congrArg nerveEquiv hy) := by
    rintro x y x' y' d d' rfl rfl h
    rw [Edge.ext h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hφ : ∀ {z z' : Z _⦋0⦌} (d : Edge z z'), nerve.homEquiv (d.map (a ≫ p')) ≫ φ z' =
      φ z ≫ nerve.homEquiv (d.map (b ≫ p)) := by
    intro z z' d
    have h₁ := hθ (d.map a)
    have h₂ := hk ((d.map a).map i)
    have h₃ := hk d
    have h₄ := hconj (((d.map a).map i).map (b ≫ p)) ((d.map a).map (T ≫ p))
      (congrArg (p.app _) (hbb _).symm) (congrArg (p.app _) (hbb _).symm)
      (congrArg (p.app _) (congrArg (fun φ : X' ⟶ X => φ.app _ (a.app _ d.edge)) hib))
    have h₅ := hconj (d.map (a ≫ G ≫ b ≫ p)) (((d.map a).map i).map (a ≫ G ≫ b ≫ p))
      (hG z) (hG z') (congrArg ((G ≫ b ≫ p).app _)
        (congrArg (fun φ : X' ⟶ X' => φ.app _ (a.app _ d.edge)) hia).symm)
    have key : ∀ {A A' B B' C C' E E' F F' M M' : D} {f : A ⟶ A'} {t : A ⟶ B} {t' : A' ⟶ B'}
        {u : B ⟶ B'} {s : B ⟶ C} {s' : B' ⟶ C'} {v : C ⟶ C'} {l : C ⟶ E} {l' : C' ⟶ E'}
        {w : E ⟶ E'} {r : E ⟶ F} {r' : E' ⟶ F'} {x : F ⟶ F'} {m : M ⟶ F} {m' : M' ⟶ F'}
        {y : M ⟶ M'} [IsIso m] [IsIso m'],
        f ≫ t' = t ≫ u → s ≫ v = u ≫ s' → v ≫ l' = l ≫ w → r ≫ x = w ≫ r' → y ≫ m' = m ≫ x →
          f ≫ t' ≫ s' ≫ l' ≫ r' ≫ inv m' = (t ≫ s ≫ l ≫ r ≫ inv m) ≫ y := by
      intro A A' B B' C C' E E' F F' M M' f t t' u s s' v l l' w r r' x m m' y _ _ e₁ e₂ e₃ e₄ e₅
      have e₆ : inv m ≫ y = x ≫ inv m' := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, e₅]
      simp only [Category.assoc, e₆]
      rw [reassoc_of% e₁, ← reassoc_of% e₂, reassoc_of% e₃, reassoc_of% e₄]
    exact key h₁ h₄ h₂ h₅ h₃
  obtain ⟨H, h₀, h₁, hH⟩ := exists_cylinder_of_natural (a ≫ p') (b ≫ p) φ hφ
  have hz : LiftsInitialHorn (a ≫ p') n (i.app _ e) := by
    refine (liftsInitialHorn_comp_iff_of_rlp ha p' _ _).2 ?_
    rwa [show a.app _ (i.app _ e) = e from congrArg (fun φ : X' ⟶ X' => φ.app _ e) hia]
  have hz' := (liftsInitialHorn_comp_iff_of_rlp hb p _ _).1 (hz.of_cylinder H h₀ h₁ fun z => by
    refine isIso_hom_of_isIso_homEquiv (componentEdge H h₀ h₁ z) ?_
    rw [hH z]
    have := hki z
    exact IsIso.comp_isIso' (θ _).isIso_hom (IsIso.comp_isIso' inferInstance
      (IsIso.comp_isIso' (hki _) (IsIso.comp_isIso' inferInstance inferInstance))))
  rwa [show b.app _ (i.app _ e) = T.app _ e from
    congrArg (fun φ : X' ⟶ X => φ.app _ e) hib] at hz'

/-- An equivalence that commutes with the maps to the nerve of a category up to natural
isomorphism preserves coCartesian edges. -/
theorem IsEquivalence.isCoCartesianEdge_app {T : X' ⟶ X} (hT : IsEquivalence T)
    {p : X ⟶ nerve D} {p' : X' ⟶ nerve D}
    (θ : ∀ x, nerveEquiv (p'.app _ x) ≅ nerveEquiv (p.app _ (T.app _ x)))
    (hθ : ∀ {x y : X' _⦋0⦌} (e : Edge x y), nerve.homEquiv (e.map p') ≫ (θ y).hom =
      (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ p)))
    {e : X' _⦋1⦌} (he : IsCoCartesianEdge p' e) : IsCoCartesianEdge p (T.app _ e) :=
  fun n => hT.liftsInitialHorn_app θ hθ (he n)

end Equivalence

end InfinityCat
