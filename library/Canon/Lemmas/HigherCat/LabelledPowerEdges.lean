import Canon.Lemmas.HigherCat.LabelledPowers
import Canon.Lemmas.InfinityCat.LabelledPushforward

/-!
# The coCartesian edges of the powers of the families with labelled equalities

When the labels have no nonzero invertible elements, an edge of a power of the families is
coCartesian over the base as soon as its value at the identity of `⟨k⟩` is: a simplex of values
at the identity extends by pushforward to a simplex of sections, and sections made of
coCartesian edges are determined by these values.

## Main results

* `InfinityCat.LabFam.exists_functor_pushforward`: a diagram of families extends by pushforward
  along an index with a map to every other.
* `InfinityCat.LabFam.isCoCartesianEdge_deltaPower_proj`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open PropFam (underInit underInitHom underInitHom_comp underInitVertex)

namespace LabFam

variable {A : Type} [AddCommMonoid A]

section Extension

variable {U J : Type} [Category.{0} U] [Category.{0} J]

/-- A morphism that composes with a morphism onto a pushforward to such a morphism is one. -/
theorem IsPushHom.of_comp {X Y Z : LabFam A} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsPushHom f)
    (hfg : IsPushHom (f ≫ g)) : IsPushHom g := by
  have hm : ∀ b, SumFam.push g.map Y.mem b = Z.mem b := fun b => by
    have h : SumFam.push (fun a => (f.map a).bind g.map) X.mem b = Z.mem b := hfg.1 b
    rwa [SumFam.push_bind, show SumFam.push f.map X.mem = Y.mem from funext hf.1] at h
  refine ⟨hm, funext fun b => ?_⟩
  by_cases hb : CanLabel g.map Y.mem Z.mem b
  · have h : (if CanLabel (fun a => (f.map a).bind g.map) X.mem Z.mem b then
        g.lab b + SumFam.push g.map f.lab b else 0) = 0 := congrFun hfg.2 b
    rw [hf.2, push_zero, Pi.zero_apply, add_zero,
      if_pos (show CanLabel (fun a => (f.map a).bind g.map) X.mem Z.mem b from ⟨hfg.1 b, hb.2⟩)]
      at h
    exact h
  · exact g.supp b hb

/-- The morphisms from the families of a diagram to their pushforwards along pointed maps
natural in the diagram, with the functor they form. -/
theorem exists_functor_of_point (H : J ⥤ LabFam A) (Φ : U × J ⥤ FinPtd.{0})
    (c : CategoryTheory.Prod.snd U J ⋙ H ⋙ index A ⟶ Φ) :
    ∃ (F : U × J ⥤ LabFam A) (θ : CategoryTheory.Prod.snd U J ⋙ H ⟶ F),
      F ⋙ index A = Φ ∧ ∀ p, IsPushHom (θ.app p) ∧ HEq (θ.app p).map (c.app p) := by
  let T := fun p : U × J => toPush (H.obj p.2) (k := (Φ.obj p).card) (c.app p)
  let M := fun {p q : U × J} (w : p ⟶ q) => liftHom (T p) (fun _ => rfl) (H.map w.2 ≫ T q)
    (Φ.map w) (c.naturality w).symm
  have hM : ∀ {p q : U × J} (w : p ⟶ q), T p ≫ M w = H.map w.2 ≫ T q := fun {p q} w =>
    comp_liftHom (T p) (fun _ => rfl) rfl _ _ _
  let F : U × J ⥤ LabFam A :=
    { obj := fun p => ⟨(Φ.obj p).card, SumFam.push (c.app p) (H.obj p.2).mem⟩
      map := fun w => M w
      map_id := fun p => eq_of_comp_eq (T p) (fun _ => rfl) rfl (Φ.map_id p)
        ((hM (𝟙 p)).trans ((congrArg (· ≫ T p) (H.map_id p.2)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)))
      map_comp := fun {p q r} w v => eq_of_comp_eq (T p) (fun _ => rfl) rfl (Φ.map_comp w v)
        ((hM (w ≫ v)).trans ((congrArg (· ≫ T r) (H.map_comp w.2 v.2)).trans
          ((Category.assoc _ _ _).trans ((congrArg (H.map w.2 ≫ ·) (hM v).symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M v) (hM w).symm).trans
              (Category.assoc _ _ _))))))) }
  exact ⟨F, { app := T, naturality := fun _ _ w => (hM w).symm }, rfl,
    fun p => ⟨⟨fun _ => rfl, rfl⟩, HEq.rfl⟩⟩

/-- A diagram of families extends by pushforward along an index with a map to every other. -/
theorem exists_functor_pushforward {i : U} (t : ∀ a, i ⟶ a)
    (ht : ∀ {a b : U} (u : a ⟶ b), t a ≫ u = t b) (hi : t i = 𝟙 i) (Φ : U × J ⥤ FinPtd.{0})
    (H : J ⥤ LabFam A) (hH : H ⋙ index A = CategoryTheory.Prod.sectR i J ⋙ Φ) :
    ∃ F : U × J ⥤ LabFam A, F ⋙ index A = Φ ∧ CategoryTheory.Prod.sectR i J ⋙ F = H ∧
      ∀ {a b : U} (u : a ⟶ b) (j : J),
        IsPushHom (F.map (CategoryTheory.Prod.mkHom u (𝟙 j))) := by
  let c : CategoryTheory.Prod.snd U J ⋙ H ⋙ index A ⟶ Φ :=
    Functor.whiskerLeft (CategoryTheory.Prod.snd U J) (eqToHom hH) ≫
      { app := fun p => Φ.map (CategoryTheory.Prod.mkHom (t p.1) (𝟙 p.2))
        naturality := fun p q w => by
          refine (Φ.map_comp _ _).symm.trans (Eq.trans ?_ (Φ.map_comp _ _))
          refine congrArg Φ.map (Prod.ext ?_ ?_)
          · exact (Category.id_comp _).trans (ht w.1).symm
          · exact (Category.comp_id _).trans (Category.id_comp _).symm }
  obtain ⟨F, θ, hF, hθ⟩ := exists_functor_of_point H Φ c
  refine ⟨F, hF, ?_, fun {a b} u j => ?_⟩
  · refine functor_ext_of_pushTransformations (P := H)
      (Functor.whiskerLeft (CategoryTheory.Prod.sectR i J) θ) (𝟙 H) (fun j => (hθ _).1)
      (fun j => IsPushHom.id _) ((congrArg (CategoryTheory.Prod.sectR i J ⋙ ·) hF).trans hH.symm)
      fun j => (hθ _).2.trans ?_
    have hc : c.app (i, j) = eqToHom (Functor.congr_obj hH j) := by
      refine (congrArg₂ (· ≫ ·) (eqToHom_app hH j) ?_).trans (Category.comp_id _)
      have h : CategoryTheory.Prod.mkHom (t i) (𝟙 j) = 𝟙 (i, j) := Prod.ext hi rfl
      exact (congrArg Φ.map h).trans (Φ.map_id _)
    refine (heq_of_eq hc).trans ?_
    exact (eqToHom_heq_id_dom _ _ _).trans HEq.rfl
  · let w : (a, j) ⟶ (b, j) := CategoryTheory.Prod.mkHom u (𝟙 j)
    have h : θ.app (a, j) ≫ F.map w = θ.app (b, j) :=
      (θ.naturality w).symm.trans ((congrArg (· ≫ _) (H.map_id j)).trans (Category.id_comp _))
    exact (hθ (a, j)).1.of_comp (h.symm ▸ (hθ (b, j)).1)

end Extension

section Power

variable {n : ℕ} {k : HigherCat.SegalGamma}

/-- An edge of a power is coCartesian over the base when its value at the identity of `⟨k⟩`
is. -/
theorem isCoCartesianEdge_deltaPower_proj (hA : ∀ a b : A, a + b = 0 → a = 0)
    (e : (deltaPower (proj A) n k : SSet.{0}) _⦋1⦌)
    (he : IsCoCartesianEdge (proj A)
      ((CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} k)) (𝟙 _) ≫
        MonoidalClosed.uncurry ((deltaPower (proj A) n k).ι ≫ fst _ _)).app (op ⦋1⦌) e)) :
    IsCoCartesianEdge (deltaPower.proj (proj A) n k) e := by
  intro m σ₀ τ hτ hσ₀
  let P := gammaUnder.{0}.obj (op k)
  let Ψ := MonoidalClosed.uncurry ((deltaPower (proj A) n k).ι ≫ fst _ _)
  have hΨ : Ψ ≫ proj A = P ◁ deltaPower.proj (proj A) n k ≫ gammaBase.{0} n k := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, deltaPower_ι_fst_comp,
      ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rfl
  let ev : ∀ {Z : SSet.{0}}, Z ⟶ P ⊗ Z := fun {Z} =>
    CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} k)) (𝟙 Z)
  have hev : ∀ {Z Z' : SSet.{0}} (φ : Z ⟶ Z'), φ ≫ ev = ev ≫ P ◁ φ := fun φ => by
    ext Δ z <;> rfl
  obtain ⟨σe, hσe, hσep⟩ := he m (σ₀ ≫ ev ≫ Ψ) (τ ≫ ev ≫ gammaBase.{0} n k)
    (by
      rw [Category.assoc, Category.assoc, hΨ, ← Category.assoc ev, ← hev, Category.assoc,
        ← Category.assoc σ₀, hτ, Category.assoc])
    (congrArg ((ev ≫ Ψ).app (op ⦋1⦌)) hσ₀)
  let U := Under (FinPtd.ofGamma.{0}.obj k)
  let J := ULift.{0} (Fin (m + 2 + 1))
  let j := stdSimplex.isoNerve.{0} (m + 2)
  let Φ := functorOfNerveMap (J := U × J)
    (CartesianMonoidalCategory.lift (nerveMap (CategoryTheory.Prod.fst U J))
      (nerveMap (CategoryTheory.Prod.snd U J) ≫ j.inv ≫ τ) ≫ gammaBase.{0} n k)
  let H := functorOfNerveMap (j.inv ≫ σe)
  obtain ⟨F, hF, hF₀, hpush⟩ := exists_functor_pushforward (i := underInit k) (underInitHom k)
    (fun u => underInitHom_comp k u) rfl Φ H (by
      apply eq_of_nerveMap_eq
      rw [nerveMap_comp', nerveMap_comp', nerveMap_functorOfNerveMap, nerveMap_functorOfNerveMap,
        Category.assoc]
      refine (congrArg (j.inv ≫ ·) hσep).trans ?_
      ext Δ σ
      rfl)
  let G : P ⊗ Δ[m + 2] ⟶ nerve (LabFam A) := P ◁ j.hom ≫ nerveProd U J ≫ nerveMap F
  have hG : G ≫ proj A = P ◁ τ ≫ gammaBase.{0} n k := by
    have hF' : nerveMap F ≫ proj A = CartesianMonoidalCategory.lift
        (nerveMap (CategoryTheory.Prod.fst U J))
        (nerveMap (CategoryTheory.Prod.snd U J) ≫ j.inv ≫ τ) ≫ gammaBase.{0} n k :=
      ((nerveMap_comp' _ _).symm.trans (congrArg nerveMap hF)).trans (nerveMap_functorOfNerveMap _)
    calc G ≫ proj A = P ◁ j.hom ≫ nerveProd U J ≫ nerveMap F ≫ proj A := rfl
      _ = P ◁ j.hom ≫ P ◁ (j.inv ≫ τ) ≫ gammaBase.{0} n k := by
          rw [hF']
          ext Δ σ
          rfl
      _ = _ := by rw [← MonoidalCategory.whiskerLeft_comp_assoc, j.hom_inv_id_assoc]
  have hedge : ∀ (z : (Δ[m + 2] : SSet.{0}) _⦋0⦌) (f : P _⦋1⦌), IsCoCartesianEdge (proj A)
      ((CartesianMonoidalCategory.lift (𝟙 P) (SSet.const z) ≫ G).app (op ⦋1⦌) f) := fun z f => by
    obtain ⟨a, b, u, rfl⟩ := ComposableArrows.mk₁_surjective f
    obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective (j.hom.app (op ⦋0⦌) z)
    have h : (CartesianMonoidalCategory.lift (𝟙 P) (SSet.const z) ≫ G).app (op ⦋1⦌)
        (ComposableArrows.mk₁ u) =
          ComposableArrows.mk₁ (F.map (CategoryTheory.Prod.mkHom u (𝟙 x))) := by
      refine (congrArg ((nerveMap F).app (op ⦋1⦌)) ?_).trans (nerveMap_app_mk₁ F _)
      have hw : j.hom.app (op ⦋1⦌) ((SSet.const z : P ⟶ Δ[m + 2]).app (op ⦋1⦌)
          (ComposableArrows.mk₁ u)) = ComposableArrows.mk₁ (𝟙 x) := by
        refine (NatTrans.naturality_apply j.hom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z).trans ?_
        exact (congrArg ((nerve J).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) hx).trans
          (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
      refine (congrArg (fun w => Functor.prod' (ComposableArrows.mk₁ u) w) hw).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact h.symm ▸ isCoCartesianEdge_mk₁ _ (hpush u x).1 (hpush u x).2
  have hle : Subcomplex.range (CartesianMonoidalCategory.lift (MonoidalClosed.curry G) τ) ≤
      deltaPower (proj A) n k := by
    rintro Δ _ ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · have e' : MonoidalClosed.curry G ≫ (ihom P).map (proj A) =
          τ ≫ MonoidalClosed.curry (gammaBase.{0} n k) := by
        rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, hG]
      exact congrArg (fun φ : Δ[m + 2] ⟶ _ => φ.app Δ z) e'
    · have hr : Subcomplex.range (MonoidalClosed.curry G) ≤
          fullSubcomplex ((ihom P).obj (nerve (LabFam A)))
            {x | ∀ f : P _⦋1⦌, IsCoCartesianEdge (proj A)
              (((homVertexEquiv _ _).symm x).app _ f)} :=
        range_le_fullSubcomplex _ fun y f => by
          rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
          exact hedge y f
      exact hr Δ ⟨z, rfl⟩
  refine ⟨Subcomplex.lift _ hle, ?_, by
    rw [deltaPower.proj, Subcomplex.lift_ι_assoc, lift_snd]⟩
  rw [← cancel_mono (deltaPower (proj A) n k).ι, Category.assoc, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, ← MonoidalClosed.curry_natural_left,
      MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_natural_left]
    refine tensor_hom_ext_of_isCoCartesianEdge hA (underInitHom k)
      (fun u => underInitHom_comp k u) ?_ (fun z a => ?_) (fun z a => ?_) ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (P ◁ _ ≫ ·) hG).trans (Eq.trans ?_
        ((congrArg (P ◁ σ₀ ≫ ·) hΨ).symm.trans (Category.assoc _ _ _).symm)))
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hτ]
    · exact hedge ((Λ[m + 2, 0]).ι.app _ z) _
    · have h := (vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ z).2.2
        (ComposableArrows.mk₁ (underInitHom k a) : P _⦋1⦌)
      exact (congrArg (fun φ : P ⟶ nerve (LabFam A) => φ.app (op ⦋1⦌) _)
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry
          (σ₀ ≫ (deltaPower (proj A) n k).ι ≫ fst _ _) z)) ▸ h
    · refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Ψ) (hev σ₀)).trans (Category.assoc _ _ _)))
      change ev ≫ P ◁ (Λ[m + 2, 0]).ι ≫ G = σ₀ ≫ ev ≫ Ψ
      rw [← hσe, ← Category.assoc, ← hev, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      have h₀ : nerveMap (CategoryTheory.Prod.sectR (underInit k) J ⋙ F) = j.inv ≫ σe :=
        (congrArg nerveMap hF₀).trans (nerveMap_functorOfNerveMap _)
      rw [← j.hom_inv_id_assoc σe, ← h₀]
      ext Δ σ
      rfl
  · rw [Category.assoc, lift_snd, Category.assoc]
    exact hτ.symm

end Power

end LabFam

end InfinityCat
