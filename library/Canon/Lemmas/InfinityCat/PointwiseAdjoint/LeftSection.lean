import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.InitialSectionAnodyne
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward
import Canon.Lemmas.InfinityCat.RelativeColimitEdge
import Canon.Lemmas.InfinityCat.InitialOverEdge

/-!
# The pointwise left adjoint of restriction of coCartesian sections: the section

Let `p : N ⟶ B` be a coCartesian fibration, `h : A ⟶ B` a map and `F` a coCartesian section of
`p` over `h`. The arrows out of values of `F` form a left fibration over the pullback of `N` to
`A`, whose pushforward to `N` has over an object `n` at `y` the compatible families of arrows from
`F` to `n` over the comma of `h` under `y`. If each of its parts over a vertex of `B` has an
initial object, and these are carried to initial objects along coCartesian edges, these objects
form a coCartesian section of `p`: the value at `F` of the left adjoint of restriction along `h`,
computed pointwise.

## Main results

* `InfinityCat.arrowsPushforward`: the family.
* `InfinityCat.exists_initialSection`: the section.
* `InfinityCat.isInitialOver_arrowsPushforwardProj`: fibrewise initial objects that stay so along
  coCartesian edges are initial over the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory
open CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {A B N X : SSet.{u}}

/-- A vertex of a left fibration lifts forwards along an edge of the base. -/
theorem exists_edge_from {q : X ⟶ B} (hq : SSet.leftFibrations q) (x : X _⦋0⦌) (f : B _⦋1⦌)
    (hf : B.δ 1 f = q.app _ x) : ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ q.app _ e = f := by
  have := hq _ (leftHornInclusions.intro (n := 0) (0 : Fin 2) (by decide))
  have sq : CommSq ((Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ SSet.const x)
      (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι q
      (yonedaEquiv.symm f) := ⟨horn.hom_ext' fun j hj ↦ by
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [horn.ι_ι_assoc, Category.assoc, const_comp, comp_const, comp_const]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hf]⟩
  refine ⟨yonedaEquiv sq.lift, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide), Category.assoc,
      sq.fac_left, comp_const, comp_const, yonedaEquiv_const]
  · rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- A left fibration after a map that transports cylinders transports them along the edges over
the transported ones. -/
theorem HasForwardTransport.comp_leftFibration {p : N ⟶ B} {𝒳 : N _⦋1⦌ → Prop}
    (hp : HasForwardTransport p 𝒳) {r : X ⟶ N} (hr : SSet.leftFibrations r) :
    HasForwardTransport (r ≫ p) fun e => 𝒳 (r.app _ e) := by
  intro A K i _ a H g hH hg hg₀ hk
  obtain ⟨l, hlp, hli, hla, hlk⟩ := hp i (a ≫ r) H (g ≫ r) (by rw [hH, Category.assoc])
    (by rw [Category.assoc, hg]) (by rw [reassoc_of% hg₀])
    (fun k => by rw [cylinderEdge_comp]; exact hk k)
  have hι (T : SSet.{u}) : ι₀ ≫ (β_ T Δ[1]).hom = endIncl 0 T := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, braiding_hom_fst, ι₀_snd, lift_fst]
    · simp only [Category.assoc, braiding_hom_snd, ι₀_fst, lift_snd]
  obtain ⟨L, hLr, hLi, hLa⟩ := hr.exists_homotopy_lift i ((β_ K Δ[1]).hom ≫ l)
    ((β_ A Δ[1]).hom ≫ g) a
    (by rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc, hli])
    (by rw [← Category.assoc, hι, hla])
    (by rw [← Category.assoc ι₀, hι, hg₀])
  have hLr' : ((β_ Δ[1] K).hom ≫ L) ≫ r = l := by
    rw [Category.assoc, hLr, SymmetricCategory.symmetry_assoc]
  refine ⟨(β_ Δ[1] K).hom ≫ L, by rw [← Category.assoc, hLr', hlp], ?_, ?_, fun k => ?_⟩
  · rw [BraidedCategory.braiding_naturality_right_assoc, hLi, SymmetricCategory.symmetry_assoc]
  · rw [← hι, Category.assoc, SymmetricCategory.symmetry_assoc, hLa]
  · change 𝒳 (r.app _ (cylinderEdge ((β_ Δ[1] K).hom ≫ L) k))
    rw [← cylinderEdge_comp, hLr']
    exact hlk k

variable (p : N ⟶ B) (h : A ⟶ B) (F : A ⟶ N)

/-- The arrows out of values of `F` into objects of `N` over the same vertex, over the pullback
of `N` to `A`. -/
abbrev arrowsFromSection : SSet.{u} :=
  sectionArrows p (pullback.snd p h ≫ F) (pullback.fst p h)

/-- Over an object `n` of `N` the compatible families of arrows from `F` to `n` over the comma. -/
abbrev arrowsPushforward : Over N :=
  endsPushforward (pullback.fst p h)
    (sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h))

variable {p h F}

/-- The family is a left fibration. -/
theorem leftFibrations_arrowsPushforward [Quasicategory N] [InnerFibration p] (hF : F ≫ p = h)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e)) :
    SSet.leftFibrations (arrowsPushforward p h F).hom :=
  endsPushforward.leftFibrations_hom (sectionArrows.leftFibrations_proj_of_source
    (by rw [Category.assoc, hF, ← pullback.condition]) fun e => hFe _)

/-- The map of the family to `B`. -/
abbrev arrowsPushforwardProj (p : N ⟶ B) (h : A ⟶ B) (F : A ⟶ N) :
    (arrowsPushforward p h F).left ⟶ B :=
  (arrowsPushforward p h F).hom ≫ p

/-- An object with fibrewise initial images along all coCartesian edges is initial over the base. -/
theorem isInitialOver_arrowsPushforwardProj [Quasicategory B] [Quasicategory N]
    (hp : IsCoCartesianFibration p) (hF : F ≫ p = h) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    {z : (arrowsPushforward p h F).left _⦋0⦌}
    (hbc : ∀ (z' : (arrowsPushforward p h F).left _⦋0⦌) (e : Edge z z'),
      IsCoCartesianEdge p ((arrowsPushforward p h F).hom.app _ e.edge) →
        IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z') :
    IsInitialOver (arrowsPushforwardProj p h F) z := by
  set r := (arrowsPushforward p h F).hom
  set π := arrowsPushforwardProj p h F
  have := hp.1
  have hr : SSet.leftFibrations r := leftFibrations_arrowsPushforward hF hFe
  have : InnerFibration r := hr.innerFibration
  have : InnerFibration π := by
    change InnerFibration (r ≫ p)
    exact ⟨innerFibrations.comp_mem _ _ hr.innerFibration.mem hp.1.mem⟩
  have : Quasicategory (arrowsPushforward p h F).left := quasicategory_of_innerFibration π
  exact isInitialOver_of_isFibrewiseInitialOver (qY := 𝟙 B) (𝒴 := fun _ => True)
    (𝒵 := fun e => IsCoCartesianEdge p (r.app _ e))
    (by rw [Category.comp_id]; exact hp.hasForwardTransport.comp_leftFibration hr)
    (fun A K i _ a H g hH hg hg₀ _ => ⟨H, Category.comp_id _, by rw [← hg, Category.comp_id],
      hH.trans (Category.comp_id _), fun _ => trivial⟩)
    (fun z => by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ hp.1 _)
    (fun _ _ => trivial) fun z' e he => hbc z' e he

/-- **Fibrewise initial objects that move to initial objects along coCartesian edges form a
coCartesian section.** -/
theorem exists_initialSection [Quasicategory B] [Quasicategory N] (hp : IsCoCartesianFibration p)
    (hF : F ≫ p = h) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    (hinit : ∀ y, ∃ z, (arrowsPushforwardProj p h F).app _ z = y ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z)
    (hbc : ∀ (z z' : (arrowsPushforward p h F).left _⦋0⦌) (e : Edge z z'),
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z →
        IsCoCartesianEdge p ((arrowsPushforward p h F).hom.app _ e.edge) →
          IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z') :
    ∃ s : B ⟶ (arrowsPushforward p h F).left, s ≫ arrowsPushforwardProj p h F = 𝟙 B ∧
      (∀ y, IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) (s.app _ y)) ∧
      ∀ e, IsCoCartesianEdge p ((s ≫ (arrowsPushforward p h F).hom).app _ e) := by
  set r := (arrowsPushforward p h F).hom
  set π := arrowsPushforwardProj p h F
  have := hp.1
  have hr : SSet.leftFibrations r := leftFibrations_arrowsPushforward hF hFe
  have : InnerFibration r := hr.innerFibration
  have : InnerFibration π := by
    change InnerFibration (r ≫ p)
    exact ⟨innerFibrations.comp_mem _ _ hr.innerFibration.mem hp.1.mem⟩
  have : Quasicategory (arrowsPushforward p h F).left := quasicategory_of_innerFibration π
  have hio : ∀ z, IsFibrewiseInitialOver π (𝟙 B) z → IsInitialOver π z := fun z hz =>
    isInitialOver_arrowsPushforwardProj hp hF hFe fun z' e he => hbc z z' e hz he
  choose m hm hmi using hinit
  obtain ⟨s, hs, hsm⟩ := IsInitialOver.exists_section m hm fun y => hio _ (hmi y)
  have hsy : ∀ y, IsInitialOver π (s.app _ y) := fun y => (hsm y).symm ▸ hio _ (hmi y)
  refine ⟨s, hs, fun y => (hsm y).symm ▸ hmi y, fun e => ?_⟩
  have hsπ : ∀ {n} (x : B.obj n), π.app n (s.app n x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) x
  obtain ⟨e', he', he'e, he'cc⟩ := hp.2 (r.app _ (s.app _ (B.δ 1 e))) e
    (hsπ (B.δ 1 e)).symm
  obtain ⟨d, hds, hdr⟩ := exists_edge_from hr (s.app _ (B.δ 1 e)) e' he'
  have hdπ : π.app _ d = e := (congrArg (p.app _) hdr).trans he'e
  have hw : IsFibrewiseInitialOver π (𝟙 B) ((arrowsPushforward p h F).left.δ 0 d) :=
    hbc _ _ (Edge.mk d hds rfl) (hsm (B.δ 1 e) ▸ hmi _) (hdr.symm ▸ he'cc)
  obtain ⟨T, hT₂, hT₁, hTπ⟩ := IsInitialOver.exists_triangle (π := π) d (s.app _ e)
    ((SSet.δ_naturality_apply s 1 e).symm.trans hds.symm) (B.σ 1 e)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) e).trans hdπ.symm)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) e).trans (hsπ e).symm)
    (hds.symm ▸ hsy _) (hio _ hw) (SSet.δ_naturality_apply s 0 e ▸ hsy _)
  let v : Edge ((arrowsPushforward p h F).left.δ 0 d)
      ((arrowsPushforward p h F).left.δ 0 (s.app _ e)) :=
    Edge.mk ((arrowsPushforward p h F).left.δ 0 T)
      (by
        rw [← hT₂]
        exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) T).symm)
      (by
        rw [← hT₁]
        exact δ_comp_δ_self_apply (i := (0 : Fin 2)) T)
  have hπy : π.app _ ((arrowsPushforward p h F).left.δ 0 d) = B.δ 0 e := by
    rw [SSet.δ_naturality_apply, hdπ]
  have hv : π.app _ v.edge = B.σ 0 (B.δ 0 e) := by
    change π.app _ ((arrowsPushforward p h F).left.δ 0 T) = _
    rw [SSet.δ_naturality_apply, hTπ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) e
  have hvI : (arrowsPushforward p h F).left.IsInvertibleEdge v.edge :=
    (hio _ hw).isInvertibleEdge (SSet.δ_naturality_apply s 0 e ▸ hsy _) v
      ((Edge.InvStruct.invStructId (π.app _ ((arrowsPushforward p h F).left.δ 0 d))).ofEq
        ((congrArg (B.σ 0) hπy).trans hv.symm))
  have hvcc : IsCoCartesianEdge p (r.app _ v.edge) :=
    isCoCartesianEdge_of_isInvertibleEdge hp.1 (v.map r) (hvI.elim fun I => ⟨(I.map r).ofEq rfl⟩)
  have h₁ := IsCoCartesianEdge.long_of_triangle hp.1 (r.app _ T)
    (by rw [← SSet.δ_naturality_apply, hT₂, hdr]; exact he'cc)
    (by rw [← SSet.δ_naturality_apply]; exact hvcc)
  rw [← SSet.δ_naturality_apply, hT₁] at h₁
  exact h₁

end InfinityCat
