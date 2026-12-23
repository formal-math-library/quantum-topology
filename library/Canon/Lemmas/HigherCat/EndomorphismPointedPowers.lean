import Canon.Lemmas.HigherCat.LabelledPowers
import Canon.Lemmas.HigherCat.UnitSectionRows
import Canon.Lemmas.InfinityCat.EndomorphismPointings

/-!
# The coCartesian edges of the powers of the pointed endomorphisms

When addition can be cancelled and no element but `0` has a negative, an edge of a power of the
pointed families is coCartesian over the base as soon as its value at the identity of `⟨k⟩` is:
a simplex of values at the identity extends by pushforward to a simplex of sections, and
sections made of coCartesian edges are determined by these values.

## Main results

* `InfinityCat.EndFam.exists_functor_pointedPushforward`
* `InfinityCat.EndFam.isCoCartesianEdge_deltaPower_pointedProj`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open PropFam (underInit underInitHom underInitHom_comp underInitVertex)

namespace EndFam

variable {A : Type} [AddCommMonoid A] [IsCancelAdd A]

section Extension

variable {U J : Type} [Category.{0} U] [Category.{0} J]

omit [IsCancelAdd A] in
/-- Pushing the pointings of a family along an identity of indices gives the family back. -/
theorem pointed_push_eqToHom (Y : Pointed A) (c : FinPtd.{0}) (e : (pointedIndex A).obj Y = c) :
    (⟨⟨c.down⟩, SumFam.push (eqToHom e) Y.2⟩ : Pointed A) = Y := by
  subst e
  obtain ⟨⟨m⟩, D⟩ := Y
  exact congrArg (Sigma.mk _) (SumFam.push_some D)

/-- A diagram of pointed families extends by pushforward along an index with a map to every
other. -/
theorem exists_functor_pointedPushforward {i : U} (t : ∀ a, i ⟶ a)
    (ht : ∀ {a b : U} (u : a ⟶ b), t a ≫ u = t b) (hi : t i = 𝟙 i) (Φ : U × J ⥤ FinPtd.{0})
    (H : J ⥤ Pointed A) (hH : H ⋙ pointedIndex A = CategoryTheory.Prod.sectR i J ⋙ Φ) :
    ∃ F : U × J ⥤ Pointed A, F ⋙ pointedIndex A = Φ ∧
      (∀ j, F.obj (i, j) = H.obj j) ∧
      ∀ {a b : U} (u : a ⟶ b) (j : J),
        (F.map (CategoryTheory.Prod.mkHom u (𝟙 j))).1.lab = 0 := by
  let c : CategoryTheory.Prod.snd U J ⋙ H ⋙ pointedIndex A ⟶ Φ :=
    Functor.whiskerLeft (CategoryTheory.Prod.snd U J) (eqToHom hH) ≫
      { app := fun p => Φ.map (CategoryTheory.Prod.mkHom (t p.1) (𝟙 p.2))
        naturality := fun p q w => by
          refine (Φ.map_comp _ _).symm.trans (Eq.trans ?_ (Φ.map_comp _ _))
          refine congrArg Φ.map (Prod.ext ?_ ?_)
          · exact (Category.id_comp _).trans (ht w.1).symm
          · exact (Category.comp_id _).trans (Category.id_comp _).symm }
  let T : U × J → Pointed A := fun p =>
    ⟨⟨(Φ.obj p).down⟩, SumFam.push (c.app p) (H.obj p.2).2⟩
  let M : ∀ {p q : U × J}, (p ⟶ q) → (T p ⟶ T q) := fun {p q} w =>
    ⟨⟨Φ.map w, SumFam.push (c.app q) (H.map w.2).1.lab⟩, by
      have h : (H.map w.2).1.lab + SumFam.push (H.map w.2).1.map (H.obj p.2).2 = (H.obj q.2).2 :=
        (H.map w.2).2
      change SumFam.push (c.app q) (H.map w.2).1.lab +
        SumFam.push (Φ.map w) (SumFam.push (c.app p) (H.obj p.2).2) =
          SumFam.push (c.app q) (H.obj q.2).2
      refine Eq.trans ?_ ((LabFam.push_add _ _ _).symm.trans (congrArg (SumFam.push (c.app q)) h))
      refine congrArg (SumFam.push (c.app q) (H.map w.2).1.lab + ·) ?_
      exact (SumFam.push_bind _ _ _).symm.trans ((congrArg (fun α => SumFam.push α (H.obj p.2).2)
        (c.naturality w).symm).trans (SumFam.push_bind _ _ _))⟩
  let F : U × J ⥤ Pointed A :=
    { obj := T
      map := fun w => M w
      map_id := fun p => pointed_hom_ext (Φ.map_id p)
      map_comp := fun w v => pointed_hom_ext (Φ.map_comp w v) }
  refine ⟨F, rfl, fun j => ?_, fun {a b} u j => ?_⟩
  · have hc : c.app (i, j) = eqToHom (Functor.congr_obj hH j) := by
      refine (congrArg₂ (· ≫ ·) (eqToHom_app hH j) ?_).trans (Category.comp_id _)
      have h : CategoryTheory.Prod.mkHom (t i) (𝟙 j) = 𝟙 (i, j) := Prod.ext hi rfl
      exact (congrArg Φ.map h).trans (Φ.map_id _)
    refine Eq.trans ?_ (pointed_push_eqToHom (H.obj j) (Φ.obj (i, j)) (Functor.congr_obj hH j))
    exact congrArg (fun α => (⟨⟨(Φ.obj (i, j)).down⟩, SumFam.push α (H.obj j).2⟩ : Pointed A)) hc
  · change SumFam.push (c.app (b, j)) (H.map (𝟙 j)).1.lab = 0
    rw [H.map_id]
    exact LabFam.push_zero _

end Extension

section Power

variable {n : ℕ} {k : HigherCat.SegalGamma}

/-- Two sections of pointed families made of coCartesian edges over the same map of indices are
equal if they agree at the identity of `⟨k⟩`. -/
theorem pointed_section_ext (hA : ∀ a b : A, a + b = 0 → a = 0)
    (f g : gammaUnder.{0}.obj (op k) ⟶ nerve (Pointed A))
    (hp : f ≫ pointedProj A = g ≫ pointedProj A)
    (hf : ∀ e, IsCoCartesianEdge (pointedProj A) (f.app (op ⦋1⦌) e))
    (hg : ∀ e, IsCoCartesianEdge (pointedProj A) (g.app (op ⦋1⦌) e))
    (h₀ : f.app _ (underInitVertex.{0} k) = g.app _ (underInitVertex.{0} k)) : f = g := by
  refine pointed_hom_ext_of_vertices f g hp fun z => ?_
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective z
  have key : ∀ φ ψ : ComposableArrows (Pointed A) 1, φ.obj 0 = ψ.obj 0 →
      IsCoCartesianEdge (pointedProj A) φ → IsCoCartesianEdge (pointedProj A) ψ →
      (nerveMap (pointedIndex A)).app (op ⦋1⦌) φ = (nerveMap (pointedIndex A)).app (op ⦋1⦌) ψ →
      φ.obj 1 = ψ.obj 1 := by
    intro φ ψ h0 hφ hψ h
    obtain ⟨x, y, α, rfl⟩ := ComposableArrows.mk₁_surjective φ
    obtain ⟨x', y', β, rfl⟩ := ComposableArrows.mk₁_surjective ψ
    obtain rfl : x = x' := h0
    obtain ⟨⟨m⟩, D⟩ := y
    obtain ⟨⟨m'⟩, D'⟩ := y'
    obtain ⟨_, h₂, hαβ⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ (pointedIndex A) α).symm.trans
      (h.trans (nerveMap_app_mk₁ (pointedIndex A) β)))
    obtain rfl : m = m' := congrArg ULift.down h₂
    have hαβ' : α.1.map = β.1.map :=
      hαβ.trans ((Category.id_comp _).trans (Category.comp_id _))
    refine congrArg (Sigma.mk _) (α.2.symm.trans (Eq.trans ?_ β.2))
    change α.1.lab + SumFam.push α.1.map x.2 = β.1.lab + SumFam.push β.1.map x.2
    rw [lab_eq_zero_of_isCoCartesianEdge_pointedProj hA α hφ,
      lab_eq_zero_of_isCoCartesianEdge_pointedProj hA β hψ]
    exact congrArg (fun γ => (0 : Fin m → A) + SumFam.push γ x.2) hαβ'
  let e : (gammaUnder.{0}.obj (op k)) _⦋1⦌ := ComposableArrows.mk₁ (underInitHom k a)
  have hs : ∀ φ : gammaUnder.{0}.obj (op k) ⟶ nerve (Pointed A),
      (φ.app (op ⦋1⦌) e).obj 0 = (φ.app (op ⦋0⦌) (underInitVertex.{0} k)).obj 0 := fun φ => by
    refine (congrArg (fun c : ComposableArrows (Pointed A) 0 => c.obj 0)
      (δ_naturality_apply φ (1 : Fin 2) e).symm).trans ?_
    exact congrArg (fun c => (φ.app (op ⦋0⦌) c).obj 0) (ComposableArrows.ext₀ rfl)
  have ht : ∀ φ : gammaUnder.{0}.obj (op k) ⟶ nerve (Pointed A),
      (φ.app (op ⦋1⦌) e).obj 1 = (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ a)).obj 0 := fun φ => by
    refine (congrArg (fun c : ComposableArrows (Pointed A) 0 => c.obj 0)
      (δ_naturality_apply φ (0 : Fin 2) e).symm).trans ?_
    exact congrArg (fun c => (φ.app (op ⦋0⦌) c).obj 0) (ComposableArrows.ext₀ rfl)
  refine ComposableArrows.ext₀ ((ht f).symm.trans ((key _ _ ?_ (hf e) (hg e)
    (congrArg (fun φ => φ.app (op ⦋1⦌) e) hp)).trans (ht g)))
  exact (hs f).trans ((congrArg (fun c : ComposableArrows (Pointed A) 0 => c.obj 0) h₀).trans
    (hs g).symm)

/-- An edge of a power is coCartesian over the base when its value at the identity of `⟨k⟩`
is. -/
theorem isCoCartesianEdge_deltaPower_pointedProj (hA : ∀ a b : A, a + b = 0 → a = 0)
    (e : (deltaPower (pointedProj A) n k : SSet.{0}) _⦋1⦌)
    (he : IsCoCartesianEdge (pointedProj A)
      ((CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} k)) (𝟙 _) ≫
        MonoidalClosed.uncurry ((deltaPower (pointedProj A) n k).ι ≫ fst _ _)).app (op ⦋1⦌) e)) :
    IsCoCartesianEdge (deltaPower.proj (pointedProj A) n k) e := by
  intro m σ₀ τ hτ hσ₀
  let P := gammaUnder.{0}.obj (op k)
  let Ψ := MonoidalClosed.uncurry ((deltaPower (pointedProj A) n k).ι ≫ fst _ _)
  have hΨ : Ψ ≫ pointedProj A =
      P ◁ deltaPower.proj (pointedProj A) n k ≫ gammaBase.{0} n k := by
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
  obtain ⟨F, hF, hF₀, hlab⟩ := exists_functor_pointedPushforward (i := underInit k)
    (underInitHom k) (fun u => underInitHom_comp k u) rfl Φ H (by
      apply eq_of_nerveMap_eq
      refine (nerveMap_comp' H (pointedIndex A)).trans (Eq.trans ?_ (nerveMap_comp' _ _).symm)
      rw [nerveMap_functorOfNerveMap, nerveMap_functorOfNerveMap, Category.assoc]
      refine (congrArg (j.inv ≫ ·) hσep).trans ?_
      ext Δ σ
      rfl)
  let G : P ⊗ Δ[m + 2] ⟶ nerve (Pointed A) := P ◁ j.hom ≫ nerveProd U J ≫ nerveMap F
  have hG : G ≫ pointedProj A = P ◁ τ ≫ gammaBase.{0} n k := by
    have hF' : nerveMap F ≫ pointedProj A = CartesianMonoidalCategory.lift
        (nerveMap (CategoryTheory.Prod.fst U J))
        (nerveMap (CategoryTheory.Prod.snd U J) ≫ j.inv ≫ τ) ≫ gammaBase.{0} n k :=
      ((nerveMap_comp' _ _).symm.trans (congrArg nerveMap hF)).trans (nerveMap_functorOfNerveMap _)
    calc G ≫ pointedProj A = P ◁ j.hom ≫ nerveProd U J ≫ nerveMap F ≫ pointedProj A := rfl
      _ = P ◁ j.hom ≫ P ◁ (j.inv ≫ τ) ≫ gammaBase.{0} n k := by
          rw [hF']
          ext Δ σ
          rfl
      _ = _ := by rw [← MonoidalCategory.whiskerLeft_comp_assoc, j.hom_inv_id_assoc]
  have hedge : ∀ (z : (Δ[m + 2] : SSet.{0}) _⦋0⦌) (f : P _⦋1⦌),
      IsCoCartesianEdge (pointedProj A)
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
    exact h.symm ▸ isCoCartesianEdge_pointedProj_mk₁ _ (hlab u x)
  have hle : Subcomplex.range (CartesianMonoidalCategory.lift (MonoidalClosed.curry G) τ) ≤
      deltaPower (pointedProj A) n k := by
    rintro Δ _ ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · have e' : MonoidalClosed.curry G ≫ (ihom P).map (pointedProj A) =
          τ ≫ MonoidalClosed.curry (gammaBase.{0} n k) := by
        rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, hG]
      exact congrArg (fun φ : Δ[m + 2] ⟶ _ => φ.app Δ z) e'
    · have hr : Subcomplex.range (MonoidalClosed.curry G) ≤
          fullSubcomplex ((ihom P).obj (nerve (Pointed A)))
            {x | ∀ f : P _⦋1⦌, IsCoCartesianEdge (pointedProj A)
              (((homVertexEquiv _ _).symm x).app _ f)} :=
        range_le_fullSubcomplex _ fun y f => by
          rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
          exact hedge y f
      exact hr Δ ⟨z, rfl⟩
  have hproj : Subcomplex.lift _ hle ≫ deltaPower.proj (pointedProj A) n k = τ := by
    rw [deltaPower.proj, Subcomplex.lift_ι_assoc, lift_snd]
  refine ⟨Subcomplex.lift _ hle, ?_, hproj⟩
  refine deltaPower_hom_ext_of_vertices _ (fun f g => pointed_hom_ext_of_vertices f g) ?_
    fun z => ?_
  · rw [Category.assoc, hproj, hτ]
  let q := deltaPower (pointedProj A) n k
  let z' := (Λ[m + 2, 0]).ι.app (op ⦋0⦌) z
  let f := CartesianMonoidalCategory.lift (𝟙 P) (SSet.const z') ≫ G
  let g := CartesianMonoidalCategory.lift (𝟙 P) (SSet.const z) ≫ P ◁ σ₀ ≫ Ψ
  have hfg : f = g := by
    refine pointed_section_ext hA f g ?_ (hedge z') (fun x => ?_) ?_
    · simp only [f, g, Category.assoc, hG, hΨ]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hτ, MonoidalCategory.whiskerLeft_comp_assoc,
        ← Category.assoc (CartesianMonoidalCategory.lift (𝟙 P) (SSet.const z)) (P ◁ _),
        lift_whiskerLeft, const_comp]
    · have h := (vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ z).2.2 x
      exact (congrArg (fun φ : P ⟶ nerve (Pointed A) => φ.app (op ⦋1⦌) x)
        ((homVertexEquiv_symm_app_eq_lift_comp_uncurry (σ₀ ≫ q.ι ≫ fst _ _) z).trans
          (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_natural_left _ _)))) ▸ h
    · obtain ⟨y, hy⟩ := ComposableArrows.mk₀_surjective (j.hom.app (op ⦋0⦌) z')
      have hl : f.app (op ⦋0⦌) (underInitVertex.{0} k) =
          ComposableArrows.mk₀ (F.obj (underInit k, y)) := by
        refine Eq.trans ?_ (nerveMap_app_mk₀ F (underInit k, y))
        change (nerveMap F).app (op ⦋0⦌) (Functor.prod' (underInitVertex.{0} k)
          (j.hom.app (op ⦋0⦌) ((SSet.const z' : P ⟶ Δ[m + 2]).app (op ⦋0⦌)
            (underInitVertex.{0} k)))) = _
        rw [const_app_vertex, hy]
        exact congrArg ((nerveMap F).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
      have hH : σe.app (op ⦋0⦌) z' = ComposableArrows.mk₀ (H.obj y) := by
        refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ y))
          (nerveMap_functorOfNerveMap (j.inv ≫ σe))).symm.trans (nerveMap_app_mk₀ H y))
        exact congrArg (σe.app (op ⦋0⦌))
          ((congrArg (fun φ => φ.app (op ⦋0⦌) z') j.hom_inv_id).symm.trans
            (congrArg (j.inv.app (op ⦋0⦌)) hy))
      refine hl.trans ((congrArg ComposableArrows.mk₀ (hF₀ y)).trans (hH.symm.trans ?_))
      refine (congrArg (fun φ => φ.app (op ⦋0⦌) z) hσe).trans ?_
      exact congrArg (Ψ.app (op ⦋0⦌)) (Prod.ext (show (SSet.const (underInitVertex.{0} k) : (q : SSet.{0}) ⟶ P).app (op ⦋0⦌)
          (σ₀.app (op ⦋0⦌) z) = underInitVertex.{0} k from const_app_vertex _ _)
        (congrArg (σ₀.app (op ⦋0⦌)) (show z = (SSet.const z : P ⟶ _).app (op ⦋0⦌)
          (underInitVertex.{0} k) from (const_app_vertex _ _).symm)))
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply (homVertexEquiv P _).symm.injective
    refine Eq.trans ?_ ((hfg.trans (congrArg (_ ≫ ·)
      (MonoidalClosed.uncurry_natural_left σ₀ (q.ι ≫ fst _ _)).symm)).trans
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry (σ₀ ≫ q.ι ≫ fst _ _) z).symm)
    exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry (MonoidalClosed.curry G) z').trans
      (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry G))
  · exact congrArg (fun φ => φ.app (op ⦋0⦌) z) hτ.symm

end Power

end EndFam

end InfinityCat
