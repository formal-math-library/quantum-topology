import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.FullSubfamily
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Families of extensions of a map

Let `q : E ⟶ B` be a coCartesian fibration and `i : Q₀ ⟶ Q` a monomorphism.  For families over `K`
of maps `Q ⟶ B` and of lifts of their restrictions to `Q₀`, the extensions of these lifts to `Q`
form a simplicial set over `K`.  If the given lifts move along coCartesian edges, it is a
coCartesian fibration, whose coCartesian edges have coCartesian values at the vertices of `Q`
(compare Lurie, *Higher topos theory*, Proposition 3.1.2.1).

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.extensionFamily`: the family, with `exists_lift` and `hom_ext`.
* `FurtherTheorems.PerfectTransforms.extensionFamily.isCoCartesianFibration_proj`
* `FurtherTheorems.PerfectTransforms.extensionFamily.isCoCartesianEdge_iff`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {Q₀ Q E B K T : SSet.{u}}

/-- The maps from `Q` to `E` that lie over a map of the family `b` and restrict along `i` to the
map of the family `e` at the same point of `K`. -/
def extensionFamily (i : Q₀ ⟶ Q) (q : E ⟶ B) (b : Q ⊗ K ⟶ B) (e : Q₀ ⊗ K ⟶ E) :
    ((ihom Q).obj E ⊗ K).Subcomplex where
  obj n := {z | ((ihom Q).map q).app n z.1 = (MonoidalClosed.curry b).app n z.2 ∧
    ((MonoidalClosed.pre i).app E).app n z.1 = (MonoidalClosed.curry e).app n z.2}
  map {U V} f z hz := by
    refine ⟨?_, ?_⟩
    · change ((ihom Q).map q).app V (((ihom Q).obj E).map f z.1) =
        (MonoidalClosed.curry b).app V (K.map f z.2)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ hz.1
    · change ((MonoidalClosed.pre i).app E).app V (((ihom Q).obj E).map f z.1) =
        (MonoidalClosed.curry e).app V (K.map f z.2)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ hz.2

namespace extensionFamily

variable {i : Q₀ ⟶ Q} {q : E ⟶ B} {b : Q ⊗ K ⟶ B} {e : Q₀ ⊗ K ⟶ E}

variable (i q b e) in
/-- The map to the parameters. -/
def proj : (extensionFamily i q b e : SSet.{u}) ⟶ K :=
  (extensionFamily i q b e).ι ≫ snd _ _

variable (i q b e) in
/-- The extensions, as a map of two variables. -/
def diagram : Q ⊗ (extensionFamily i q b e : SSet.{u}) ⟶ E :=
  MonoidalClosed.uncurry ((extensionFamily i q b e).ι ≫ fst _ _)

/-- The conditions on the simplices, as an equality of maps to the maps to the base. -/
theorem ι_comp_map : (extensionFamily i q b e).ι ≫ fst _ _ ≫ (ihom Q).map q =
    proj i q b e ≫ MonoidalClosed.curry b := by
  ext n z
  exact z.2.1

/-- The conditions on the simplices, as an equality of maps to the maps out of `Q₀`. -/
theorem ι_comp_pre : (extensionFamily i q b e).ι ≫ fst _ _ ≫ (MonoidalClosed.pre i).app E =
    proj i q b e ≫ MonoidalClosed.curry e := by
  ext n z
  exact z.2.2

/-- The extensions lie over the given maps to the base. -/
theorem diagram_comp : diagram i q b e ≫ q = Q ◁ proj i q b e ≫ b := by
  rw [diagram, ← MonoidalClosed.uncurry_natural_right, Category.assoc, ι_comp_map,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

/-- The extensions restrict to the given maps. -/
theorem restrict_diagram : i ▷ _ ≫ diagram i q b e = Q₀ ◁ proj i q b e ≫ e := by
  rw [diagram, ← MonoidalClosed.uncurry_pre_app, Category.assoc, ι_comp_pre,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

/-- Maps to the family are families of extensions. -/
theorem exists_lift (F : Q ⊗ T ⟶ E) (s : T ⟶ K) (hF : F ≫ q = Q ◁ s ≫ b)
    (hi : i ▷ T ≫ F = Q₀ ◁ s ≫ e) :
    ∃ h : T ⟶ (extensionFamily i q b e : SSet.{u}),
      Q ◁ h ≫ diagram i q b e = F ∧ h ≫ proj i q b e = s := by
  have hr : Subcomplex.range (lift (MonoidalClosed.curry F) s) ≤ extensionFamily i q b e := by
    rintro n _ ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · change (MonoidalClosed.curry F ≫ (ihom Q).map q).app n t =
        (s ≫ MonoidalClosed.curry b).app n t
      rw [← MonoidalClosed.curry_natural_right, hF, MonoidalClosed.curry_natural_left]
    · change (MonoidalClosed.curry F ≫ (MonoidalClosed.pre i).app E).app n t =
        (s ≫ MonoidalClosed.curry e).app n t
      rw [MonoidalClosed.curry_pre_app, hi, MonoidalClosed.curry_natural_left]
  refine ⟨Subcomplex.lift _ hr, ?_, ?_⟩
  · rw [diagram, ← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι_assoc, lift_fst,
      MonoidalClosed.uncurry_curry]
  · rw [proj, Subcomplex.lift_ι_assoc, lift_snd]

/-- Maps to the family are determined by their extensions and their parameters. -/
theorem hom_ext {h h' : T ⟶ (extensionFamily i q b e : SSet.{u})}
    (hd : Q ◁ h ≫ diagram i q b e = Q ◁ h' ≫ diagram i q b e)
    (hp : h ≫ proj i q b e = h' ≫ proj i q b e) : h = h' := by
  rw [← cancel_mono (extensionFamily i q b e).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ (MonoidalClosed.uncurry_injective ?_) ?_
  · rw [Category.assoc, Category.assoc, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_natural_left]
    exact hd
  · rw [Category.assoc, Category.assoc]
    exact hp

/-- The comparison map of internal homs of a monomorphism and an inner fibration. -/
theorem exists_comparison (i : Q₀ ⟶ Q) [Mono i] (hq : InnerFibration q) :
    ∃ (P : SSet.{u}) (π : (ihom Q).obj E ⟶ P) (f : P ⟶ (ihom Q₀).obj E) (g : P ⟶ (ihom Q).obj B),
      IsPullback f g ((ihom Q₀).map q) ((MonoidalClosed.pre i).app B) ∧
        π ≫ f = (MonoidalClosed.pre i).app E ∧ π ≫ g = (ihom Q).map q ∧ InnerFibration π :=
  let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i q
  ⟨sq.pt, sq.π, sq.fst, sq.snd, sq.isPullback, sq.π_fst, sq.π_snd,
    innerFibration_pullbackObjObjπ sq⟩

/-- The family as a base change of the comparison map. -/
theorem exists_isPullback (he : e ≫ q = i ▷ K ≫ b) {P : SSet.{u}} {π : (ihom Q).obj E ⟶ P}
    {f : P ⟶ (ihom Q₀).obj E} {g : P ⟶ (ihom Q).obj B}
    (hP : IsPullback f g ((ihom Q₀).map q) ((MonoidalClosed.pre i).app B))
    (hf : π ≫ f = (MonoidalClosed.pre i).app E) (hg : π ≫ g = (ihom Q).map q) :
    ∃ γ : K ⟶ P, γ ≫ f = MonoidalClosed.curry e ∧ γ ≫ g = MonoidalClosed.curry b ∧
      IsPullback ((extensionFamily i q b e).ι ≫ fst _ _) (proj i q b e) π γ := by
  have hw : MonoidalClosed.curry e ≫ (ihom Q₀).map q =
      MonoidalClosed.curry b ≫ (MonoidalClosed.pre i).app B := by
    rw [← MonoidalClosed.curry_natural_right, he, MonoidalClosed.curry_pre_app]
  have hγf := hP.lift_fst _ _ hw
  have hγg := hP.lift_snd _ _ hw
  have hs (s : PullbackCone π (hP.lift _ _ hw)) :
      ∃ h : s.pt ⟶ (extensionFamily i q b e : SSet.{u}),
        Q ◁ h ≫ diagram i q b e = MonoidalClosed.uncurry s.fst ∧ h ≫ proj i q b e = s.snd := by
    refine exists_lift _ _ ?_ ?_
    · rw [← MonoidalClosed.uncurry_natural_right, ← hg, reassoc_of% s.condition, hγg,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    · rw [← MonoidalClosed.uncurry_pre_app, ← hf, reassoc_of% s.condition, hγf,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  refine ⟨hP.lift _ _ hw, hγf, hγg, ⟨⟨hP.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (hs s).choose) (fun s => ?_) (fun s => (hs s).choose_spec.2) fun s m h₁ h₂ => ?_⟩⟩⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, hf, hγf]
    exact ι_comp_pre
  · rw [Category.assoc, Category.assoc, Category.assoc, hg, hγg]
    exact ι_comp_map
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left]
    exact (hs s).choose_spec.1
  · refine hom_ext (Eq.trans ?_ (hs s).choose_spec.1.symm) (h₂.trans (hs s).choose_spec.2.symm)
    rw [diagram, ← MonoidalClosed.uncurry_natural_left, h₁]

/-- The family is an inner fibration over the parameters. -/
theorem innerFibration_proj [Mono i] (hq : InnerFibration q) (he : e ≫ q = i ▷ K ≫ b) :
    InnerFibration (proj i q b e) := by
  obtain ⟨P, π, f, g, hP, hf, hg, hπ⟩ := exists_comparison i hq
  obtain ⟨γ, -, -, sq⟩ := exists_isPullback he hP hf hg
  exact ⟨MorphismProperty.of_isPullback sq hπ.mem⟩

/-- The values of an edge of the maps out of `Q`. -/
theorem diagram_app (x : Q _⦋0⦌) (w : (extensionFamily i q b e : SSet.{u}) _⦋1⦌) :
    (diagram i q b e).app _ (Q.σ 0 x, w) = ((ihom.ev Q).app E).app _ (Q.σ 0 x, w.1.1) := by
  rw [diagram, MonoidalClosed.uncurry_eq]
  rfl

/-- An edge of extensions with coCartesian values is coCartesian. -/
theorem isCoCartesianEdge_proj [Quasicategory B] [Mono i] (hq : InnerFibration q)
    (he : e ≫ q = i ▷ K ≫ b) (w : (extensionFamily i q b e : SSet.{u}) _⦋1⦌)
    (hw : ∀ x : Q _⦋0⦌, IsCoCartesianEdge q ((diagram i q b e).app _ (Q.σ 0 x, w))) :
    IsCoCartesianEdge (proj i q b e) w := by
  obtain ⟨P, π, f, g, hP, hf, hg, hπ⟩ := exists_comparison i hq
  obtain ⟨γ, -, -, sq⟩ := exists_isPullback he hP hf hg
  have : InnerFibration g := ⟨MorphismProperty.of_isPullback hP
    (inferInstance : InnerFibration ((ihom Q₀).map q)).mem⟩
  have := quasicategory_of_innerFibration g
  refine IsCoCartesianEdge.of_isPullback sq (IsCoCartesianEdge.of_comp (q := g) hπ ?_ ?_)
  · rw [hg]
    exact isCoCartesianEdge_ihom_map hq _ fun x =>
      cast (congrArg (IsCoCartesianEdge q) (diagram_app x w)) (hw x)
  · refine IsCoCartesianEdge.of_isPullback hP (isCoCartesianEdge_ihom_map hq _ fun x => ?_)
    refine cast (congrArg (IsCoCartesianEdge q) ((diagram_app (i.app _ x) w).trans ?_))
      (hw (i.app _ x))
    have h := congrArg (fun φ : Q₀ ⊗ (ihom Q).obj E ⟶ E => φ.app (op ⦋1⦌) (Q₀.σ 0 x, w.1.1))
      (MonoidalClosed.id_tensor_pre_app_comp_ev i E)
    have h' := congrArg (fun φ : (ihom Q).obj E ⟶ (ihom Q₀).obj E =>
      ((ihom.ev Q₀).app E).app (op ⦋1⦌) (Q₀.σ 0 x, φ.app (op ⦋1⦌) w.1.1)) hf
    have h₀ := congrArg (fun y => ((ihom.ev Q).app E).app (op ⦋1⦌)
      ((y, w.1.1) : (Q ⊗ (ihom Q).obj E : SSet.{u}) _⦋1⦌)) (σ_naturality_apply i 0 x)
    exact h₀.symm.trans (h.symm.trans h'.symm)

/-- Extensions move along the edges of the parameters along which the given lifts move. -/
theorem exists_coCartesian_lift [Mono i] (hq : IsCoCartesianFibration q)
    (he : e ≫ q = i ▷ K ≫ b)
    (hec : ∀ (κ : K _⦋1⦌) (x : Q₀ _⦋0⦌), IsCoCartesianEdge q (e.app _ (Q₀.σ 0 x, κ)))
    (z : (extensionFamily i q b e : SSet.{u}) _⦋0⦌) (κ : K _⦋1⦌)
    (hκ : K.δ 1 κ = (proj i q b e).app _ z) :
    ∃ w : (extensionFamily i q b e : SSet.{u}) _⦋1⦌,
      (extensionFamily i q b e : SSet.{u}).δ 1 w = z ∧ (proj i q b e).app _ w = κ ∧
        ∀ x : Q _⦋0⦌, IsCoCartesianEdge q ((diagram i q b e).app _ (Q.σ 0 x, w)) := by
  let k : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm κ
  have hk : k.app _ (stdSimplex.obj₀Equiv.symm 0) = (proj i q b e).app _ z :=
    (yonedaEquiv_symm_app_zero κ).trans hκ
  have hstart : ∀ R : SSet.{u}, (ι₀ : R ⟶ R ⊗ Δ[1]) ≫ R ◁ k =
      lift (𝟙 R) (SSet.const z) ≫ R ◁ proj i q b e := fun R =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      rw [Category.assoc, whiskerLeft_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
        const_comp, ← Category.assoc, ι₀_snd, const_comp, hk])
  have hval : ∀ {R W : SSet.{u}} (x : R _⦋0⦌) (h : (Δ[1] : SSet.{u}) ⟶ W) (F : R ⊗ W ⟶ E),
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ R ◁ h ≫ F) =
        F.app _ (R.σ 0 x, SSet.yonedaEquiv h) := fun {R W} x h F => by
    rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    exact congrArg (fun y => F.app _ (y, SSet.yonedaEquiv h)) (SSet.yonedaEquiv_const_one x)
  obtain ⟨G, hG, hGi, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy_of_mono i
    (lift (𝟙 Q) (SSet.const z) ≫ diagram i q b e) (Q ◁ k ≫ b) (Q₀ ◁ k ≫ e)
    (by rw [Category.assoc, diagram_comp, ← Category.assoc, hstart, Category.assoc])
    (by rw [Category.assoc, he, whisker_exchange_assoc])
    (by
      rw [← Category.assoc, hstart, Category.assoc, ← restrict_diagram, ← Category.assoc,
        ← Category.assoc, lift_whiskerRight, comp_lift, Category.comp_id, comp_const,
        Category.id_comp])
    (fun x => by
      rw [hval, Equiv.apply_symm_apply]
      exact hec κ x)
  obtain ⟨h, hh, hp⟩ := exists_lift G k hG hGi
  refine ⟨SSet.yonedaEquiv h, ?_, ?_, fun x => ?_⟩
  · have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ h =
        SSet.const z := by
      refine hom_ext ?_ (by rw [Category.assoc, hp, const_comp, hk, const_comp])
      have hf : ∀ {W : SSet.{u}} (y : W _⦋0⦌), Q ◁ (SSet.const y : (Δ[0] : SSet.{u}) ⟶ W) =
          fst Q Δ[0] ≫ lift (𝟙 Q) (SSet.const y) := fun y =>
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh, hf, hf, Category.assoc,
        Category.assoc, ← hG₀]
      rfl
    rw [const_comp] at h₀
    exact (δ_one_yonedaEquiv h).trans ((InfinityCat.const_app_vertex _ _).symm.trans
      ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h₀).trans
        (InfinityCat.const_app_vertex _ _)))
  · rw [← SSet.yonedaEquiv_comp, hp, Equiv.apply_symm_apply]
  · have := hGc x
    rwa [← hh, hval] at this

/-- **Families of extensions** are coCartesian fibrations if the given lifts move along
coCartesian edges. -/
theorem isCoCartesianFibration_proj [Quasicategory B] [Mono i] (hq : IsCoCartesianFibration q)
    (he : e ≫ q = i ▷ K ≫ b)
    (hec : ∀ (κ : K _⦋1⦌) (x : Q₀ _⦋0⦌), IsCoCartesianEdge q (e.app _ (Q₀.σ 0 x, κ))) :
    IsCoCartesianFibration (proj i q b e) :=
  ⟨innerFibration_proj hq.1 he, fun z κ hκ => by
    obtain ⟨w, hw, hwκ, hwc⟩ := exists_coCartesian_lift hq he hec z κ hκ
    exact ⟨w, hw, hwκ, isCoCartesianEdge_proj hq.1 he w hwc⟩⟩

/-- **CoCartesian edges of extensions** are those with coCartesian values. -/
theorem isCoCartesianEdge_iff [Quasicategory B] [Quasicategory K] [Mono i]
    (hq : IsCoCartesianFibration q) (he : e ≫ q = i ▷ K ≫ b)
    (hec : ∀ (κ : K _⦋1⦌) (x : Q₀ _⦋0⦌), IsCoCartesianEdge q (e.app _ (Q₀.σ 0 x, κ)))
    (w : (extensionFamily i q b e : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (proj i q b e) w ↔
      ∀ x : Q _⦋0⦌, IsCoCartesianEdge q ((diagram i q b e).app _ (Q.σ 0 x, w)) := by
  refine ⟨fun h x => ?_, isCoCartesianEdge_proj hq.1 he w⟩
  have hp := isCoCartesianFibration_proj hq he hec
  have := hp.1
  have := hq.1
  obtain ⟨w₀, hsrc, hw₀, hwc⟩ := exists_coCartesian_lift hq he hec _ _
    (δ_naturality_apply (proj i q b e) 1 w).symm
  obtain ⟨σ, h₂, h₁, hσ⟩ := (isCoCartesianEdge_proj hq.1 he w₀ hwc).exists_two_simplex w hsrc.symm
    (K.σ 1 ((proj i q b e).app _ w₀)) (δ_comp_σ_succ_apply (i := 1) _)
    ((δ_comp_σ_self_apply (i := 1) _).trans hw₀)
  have hr : IsCoCartesianEdge (proj i q b e) ((extensionFamily i q b e : SSet.{u}).δ 0 σ) :=
    Straightening.isCoCartesianEdge_second hp σ
      (h₂.symm ▸ isCoCartesianEdge_proj hq.1 he w₀ hwc) (h₁.symm ▸ h)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := K.δ 0 ((proj i q b e).app _ w₀)) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)
  let v : (extensionFamily i q b e : SSet.{u}) ⟶ E := lift (SSet.const x) (𝟙 _) ≫ diagram i q b e
  have hv : ∀ y, v.app (op ⦋1⦌) y = (diagram i q b e).app _ (Q.σ 0 x, y) := fun y =>
    congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (diagram i q b e).app _ (Q.map φ.op x, y))
      (Subsingleton.elim _ _)
  rw [← hv, ← h₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
  · rw [← δ_naturality_apply, h₂, hv]
    exact hwc x
  · rw [← δ_naturality_apply]
    exact isCoCartesianEdge_of_invStruct q ⟨(I.map v).ofEq rfl⟩

end extensionFamily

end FurtherTheorems.PerfectTransforms
