import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineValue

/-!
# A torsor of the multiplicative group is the bundle of frames of its line

A point of the torsor over a point of the base is given by the values at it of generators of the
line on a cover, which may be any compatible invertible functions.  So maps of torsors are given
by what they do to generators of the lines.

## Main results

* `AlgebraicGeometry.SchemeTorsor.existsUnique_point`: points from values.
* `AlgebraicGeometry.SchemeTorsor.point_ext`: points with equal values are equal.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_mapOver`: maps of torsors from maps of generators.
* `AlgebraicGeometry.SchemeTorsor.mapOver_ext`: maps of torsors with equal effect on generators.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

open Scheme.Modules (IsGenerator)

variable {k : Type u} [Field k] {Y Y' Z : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (multiplicativeGroup k) Y}

/-- A global section with invertible function gives one point over each point of the base for
each invertible value. -/
theorem existsUnique_point_top {s : Γ(P.characterLine, ⊤)} (hs : IsUnit (P.lineFun s))
    (b : Z ⟶ Y) (v : Γ(Z.left, ⊤)ˣ) :
    ∃! p : Z ⟶ P.tot, p ≫ P.proj = b ∧
      ∀ h, lineValue p (U := ⊤) (W := ⊤) h s = (v : Γ(Z.left, ⊤)) := by
  have htop : ∀ {T : Over (Spec (CommRingCat.of k))} (q : T ⟶ P.tot),
      (⊤ : T.left.Opens) ≤ (q ≫ P.proj).left ⁻¹ᵁ ⊤ := fun _ _ _ => Set.mem_univ _
  have hunit : ∀ {T : Over (Spec (CommRingCat.of k))} (q : T ⟶ P.tot),
      IsUnit (lineValue q (htop q) s) := fun q =>
    hs.map (q.left.appLE (P.proj.left ⁻¹ᵁ ⊤) ⊤ (htop q)).hom
  obtain ⟨h, hh⟩ := MultiplicativePoint.exists_coordinate_eq (hunit (𝟙 P.tot)).unit⁻¹
  have hval : ∀ {T : Over (Spec (CommRingCat.of k))} (q : T ⟶ P.tot),
      lineValue q (htop q) s * MultiplicativePoint.coordinate (q ≫ h) = 1 := fun q => by
    have e := lineValue_comp q (𝟙 P.tot) (W' := ⊤) (htop (𝟙 P.tot)) (fun _ _ => Set.mem_univ _) s
    rw [lineValue_congr (Category.comp_id q)] at e
    rw [e, MultiplicativePoint.coordinate_comp, hh, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (map_mul (q.left.appLE ⊤ ⊤ le_top).hom _ _).symm.trans
      ((congrArg _ (hunit (𝟙 P.tot)).mul_val_inv).trans (map_one _))
  have hact : P.act ≫ h = (fst _ _ ≫ h) * snd _ _ := by
    refine MultiplicativePoint.coordinate_injective ((hunit P.act).mul_left_cancel ?_)
    rw [hval, MultiplicativePoint.coordinate_mul]
    have e₁ := lineValue_act (fst P.tot _) (snd P.tot _) (htop (fst P.tot _))
      (htop (lift (fst _ _) (snd _ _) ≫ P.act)) s
    have e₂ : lineValue (lift (fst P.tot _) (snd P.tot _) ≫ P.act)
        (htop (lift (fst _ _) (snd _ _) ≫ P.act)) s = lineValue P.act (htop P.act) s :=
      lineValue_congr (by simp) _ s
    have e₃ : (P.tot ⊗ multiplicativeGroup k).left.presheaf.map (homOfLE le_top).op
        (MultiplicativePoint.coordinate (snd P.tot (multiplicativeGroup k))) =
          MultiplicativePoint.coordinate (snd P.tot _) :=
      ConcreteCategory.congr_hom ((P.tot ⊗ multiplicativeGroup k).left.presheaf.map_id _) _
    rw [e₂, e₃] at e₁
    rw [mul_left_comm, e₁, mul_comm]
    exact (hval (fst P.tot _)).symm
  let φ : P ⟶ SchemeTorsor.trivial (multiplicativeGroup k) Y :=
    { hom := lift P.proj h
      hom_proj := lift_fst _ _
      act_hom := by
        change P.act ≫ lift P.proj h =
          lift (fst _ _ ≫ lift P.proj h) (snd _ _) ≫
            lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
        apply CartesianMonoidalCategory.hom_ext
        · simp [P.act_proj]
        · simp [hact, MonObj.comp_mul] }
  have : IsIso (lift P.proj h) := isIso_hom φ
  obtain ⟨c, hc⟩ := MultiplicativePoint.exists_coordinate_eq (Z := Z) v⁻¹
  have key : ∀ p : Z ⟶ P.tot, (p ≫ P.proj = b ∧
      ∀ h', lineValue p (U := ⊤) (W := ⊤) h' s = (v : Γ(Z.left, ⊤))) ↔
        p ≫ lift P.proj h = lift b c := fun p => by
    constructor
    · rintro ⟨hb, hv⟩
      have hph : p ≫ h = c := by
        refine MultiplicativePoint.coordinate_injective (v.isUnit.mul_left_cancel ?_)
        rw [hc, Units.mul_inv, ← hv (htop p), hval]
      rw [comp_lift, hb, hph]
    · intro e
      have hb : p ≫ P.proj = b := by
        simpa using congrArg (fun m => m ≫ fst _ _) e
      have hph : p ≫ h = c := by
        simpa using congrArg (fun m => m ≫ snd _ _) e
      refine ⟨hb, fun h' => ?_⟩
      have e' := hval p
      rw [hph, hc] at e'
      exact (Units.mul_inv_eq_one).1 e'
  refine ⟨lift b c ≫ inv (lift P.proj h), (key _).2
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]), fun p hp => ?_⟩
  rw [← (key p).1 hp]
  simp

/-- A section with invertible function gives one point over each point of its domain for each
invertible value. -/
theorem existsUnique_point_of_isUnit {U : Y.left.Opens} {s : Γ(P.characterLine, U)}
    (hs : IsUnit (P.lineFun s)) (b : Z ⟶ Y) (hb : (⊤ : Z.left.Opens) ≤ b.left ⁻¹ᵁ U)
    (v : Γ(Z.left, ⊤)ˣ) :
    ∃! p : Z ⟶ P.tot, p ≫ P.proj = b ∧
      ∀ h, lineValue p (U := U) (W := ⊤) h s = (v : Γ(Z.left, ⊤)) := by
  let m := MapOver.ofPullback P (openι U)
  have htop : (⊤ : (openOver U).left.Opens) ≤ (openι U).left ⁻¹ᵁ U :=
    (Scheme.Opens.ι_preimage_self U).ge
  let s' : Γ((P.pullback (openι U)).characterLine, ⊤) :=
    (P.pullback (openι U)).characterLine.presheaf.map (homOfLE htop).op
      ((bundleComparison m (FDComod.character k (1 : ℤ))).app U s)
  have hs' : IsUnit ((P.pullback (openι U)).lineFun s') := by
    refine ((P.pullback (openι U)).lineFun_map htop _).symm ▸ ?_
    exact ((lineFun_bundleComparison m s).symm ▸ hs.map _).map _
  obtain ⟨q, hq, -⟩ := openOver_lift U b (by
    rintro _ ⟨z, rfl⟩
    exact hb (Set.mem_univ z))
  have hval : ∀ (p' : Z ⟶ (P.pullback (openι U)).tot) h h',
      lineValue (p' ≫ m.hom) (U := U) (W := ⊤) h s = lineValue p' (U := ⊤) (W := ⊤) h' s' := by
    intro p' h h'
    refine (lineValue_comp_mapOver m p'
      (fun x _ => htop (Set.mem_univ ((p' ≫ (P.pullback (openι U)).proj).left x))) h s).trans ?_
    exact (lineValue_map p' h' htop _).symm
  obtain ⟨p', ⟨hp', hv'⟩, huniq⟩ := existsUnique_point_top hs' q v
  have hbase : (p' ≫ m.hom) ≫ P.proj = b := by
    rw [comp_mapOver_proj, hp', hq]
  refine ⟨p' ≫ m.hom, ⟨hbase, fun h => (hval p' h fun _ _ => Set.mem_univ _).trans (hv' _)⟩,
    fun p ⟨hp, hv⟩ => ?_⟩
  let p'' := (P.isPullback_pullbackFst (openι U)).lift p q (by rw [hp, hq])
  have hp'' : p'' ≫ m.hom = p := IsPullback.lift_fst _ _ _ _
  rw [← hp'', huniq p'' ⟨IsPullback.lift_snd _ _ _ _, fun h' => ?_⟩]
  rw [← hval p'' (by rw [hp'', hp]; exact hb) h', lineValue_congr hp'']
  exact hv _

/-- Functions on an open subscheme pulled back to it as a scheme. -/
theorem injective_appLE_openι {W : Z.left.Opens} :
    Function.Injective ((openι W).left.appLE W ⊤ (Scheme.Opens.ι_preimage_self W).ge) :=
  (ConcreteCategory.bijective_of_isIso (W.ι.appLE W ⊤ W.ι_preimage_self.ge)).1

variable {I : Type*} {U : I → Y.left.Opens}

/-- **Points with equal values on generators of a cover are equal.** -/
theorem point_ext (hU : IsOpenCover U) {s : ∀ i, Γ(P.characterLine, U i)}
    (hs : ∀ i, IsGenerator P.characterLine (s i)) {p p' : Z ⟶ P.tot}
    (hb : p ≫ P.proj = p' ≫ P.proj)
    (h : ∀ i h₁ h₂, lineValue p (W := (p ≫ P.proj).left ⁻¹ᵁ U i) h₁ (s i) =
      lineValue p' (W := (p ≫ P.proj).left ⁻¹ᵁ U i) h₂ (s i)) : p = p' := by
  let W : I → Z.left.Opens := fun i => (p ≫ P.proj).left ⁻¹ᵁ U i
  refine openOver_hom_ext (hU.comap (p ≫ P.proj).left.base.hom : IsOpenCover W) fun i => ?_
  change openι (W i) ≫ p = openι (W i) ≫ p'
  have hin : (⊤ : (openOver (W i)).left.Opens) ≤ (openι (W i)).left ⁻¹ᵁ W i :=
    (Scheme.Opens.ι_preimage_self (W i)).ge
  have hW : (⊤ : (openOver (W i)).left.Opens) ≤ ((openι (W i) ≫ p) ≫ P.proj).left ⁻¹ᵁ U i :=
    hin
  obtain ⟨q, -, huniq⟩ := existsUnique_point_of_isUnit (P.isUnit_lineFun (hs i))
    ((openι (W i) ≫ p) ≫ P.proj) hW
    (isUnit_lineValue P (hs i) (openι (W i) ≫ p) hW).unit
  rw [huniq _ ⟨rfl, fun _ => rfl⟩,
    ← huniq (openι (W i) ≫ p') ⟨by rw [Category.assoc, ← hb, Category.assoc], fun h' => ?_⟩]
  refine (lineValue_comp (openι (W i)) p' (W := W i) (hb ▸ le_rfl) hin (s i)).trans ?_
  rw [← h i le_rfl (hb ▸ le_rfl)]
  exact (lineValue_comp (openι (W i)) p (W := W i) le_rfl hin (s i)).symm

/-- **Points from values on generators of a cover**, compatible with the changes of generators. -/
theorem existsUnique_point (hU : IsOpenCover U) {s : ∀ i, Γ(P.characterLine, U i)}
    (hs : ∀ i, IsGenerator P.characterLine (s i)) (b : Z ⟶ Y)
    (v : ∀ i, Γ(Z.left, b.left ⁻¹ᵁ U i)) (hv : ∀ i, IsUnit (v i))
    (hcompat : ∀ (i j : I) (V : Y.left.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (r : Γ(Y.left, V)),
      P.characterLine.res hj (s j) = r • P.characterLine.res hi (s i) →
        Z.left.presheaf.map (homOfLE (b.left.preimage_mono hj)).op (v j) =
          b.left.appLE V _ le_rfl r *
            Z.left.presheaf.map (homOfLE (b.left.preimage_mono hi)).op (v i)) :
    ∃! p : Z ⟶ P.tot, p ≫ P.proj = b ∧
      ∀ i h, lineValue p (W := b.left ⁻¹ᵁ U i) h (s i) = v i := by
  let W : I → Z.left.Opens := fun i => b.left ⁻¹ᵁ U i
  have hWc : IsOpenCover W := hU.comap b.left.base.hom
  have hin : ∀ i, (⊤ : (openOver (W i)).left.Opens) ≤ (openι (W i)).left ⁻¹ᵁ W i := fun i =>
    (Scheme.Opens.ι_preimage_self (W i)).ge
  choose p hp hpu using fun i => existsUnique_point_of_isUnit (P.isUnit_lineFun (hs i))
    (openι (W i) ≫ b) (hin i)
    ((hv i).map ((openι (W i)).left.appLE (W i) ⊤ (hin i)).hom).unit
  have hagree : ∀ (i j) (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ openOver (W i))
      (c : T ⟶ openOver (W j)), a ≫ openι (W i) = c ≫ openι (W j) → a ≫ p i = c ≫ p j := by
    intro i j T a c hac
    let V := U i ⊓ U j
    let e := a ≫ openι (W i)
    have hei : (⊤ : T.left.Opens) ≤ e.left ⁻¹ᵁ W i := fun z _ => hin i (Set.mem_univ (a.left z))
    have hej : (⊤ : T.left.Opens) ≤ (c ≫ openι (W j)).left ⁻¹ᵁ W j := fun z _ =>
      hin j (Set.mem_univ (c.left z))
    rw [← hac] at hej
    have heV : (⊤ : T.left.Opens) ≤ (e ≫ b).left ⁻¹ᵁ V := fun z hz => ⟨hei hz, hej hz⟩
    obtain ⟨r, hr⟩ := (hs i V inf_le_left).2 (P.characterLine.res inf_le_right (s j))
    have hsj : IsGenerator P.characterLine (P.characterLine.res (inf_le_right : V ≤ U j) (s j)) :=
      (hs j).res inf_le_right
    obtain ⟨q, -, huniq⟩ := existsUnique_point_of_isUnit (P.isUnit_lineFun hsj) (e ≫ b) heV
      ((hv j).map (e.left.appLE (W j) ⊤ hej).hom).unit
    have hbi : (a ≫ p i) ≫ P.proj = e ≫ b := by rw [Category.assoc, (hp i).1, Category.assoc]
    have hbj : (c ≫ p j) ≫ P.proj = e ≫ b := by
      rw [Category.assoc, (hp j).1, ← Category.assoc, ← hac]
    have hvi : ∀ h, lineValue (a ≫ p i) (U := U i) (W := ⊤) h (s i) =
        e.left.appLE (W i) ⊤ hei (v i) := fun h => by
      refine (lineValue_comp a (p i) (W := ⊤) (by rw [(hp i).1]; exact hin i)
        (fun _ _ => Set.mem_univ _) (s i)).trans ?_
      refine (congrArg _ ((hp i).2 _)).trans ?_
      exact ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE a.left (openι (W i)).left (W i) ⊤ ⊤ _ _) (v i)
    have hvj : ∀ h, lineValue (c ≫ p j) (U := U j) (W := ⊤) h (s j) =
        e.left.appLE (W j) ⊤ hej (v j) := fun h => by
      refine (lineValue_comp c (p j) (W := ⊤) (by rw [(hp j).1]; exact hin j)
        (fun _ _ => Set.mem_univ _) (s j)).trans ?_
      refine (congrArg _ ((hp j).2 _)).trans ?_
      refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE c.left
        (openι (W j)).left (W j) ⊤ ⊤ _ _) (v j)).trans ?_
      simp only [e, hac]
      rfl
    refine (huniq _ ⟨hbi, fun h => ?_⟩).trans (huniq _ ⟨hbj, fun h => ?_⟩).symm
    · have hle : (⊤ : T.left.Opens) ≤ e.left ⁻¹ᵁ b.left ⁻¹ᵁ V := heV
      have key := congrArg (e.left.appLE (b.left ⁻¹ᵁ V) ⊤ hle)
        (hcompat i j V inf_le_left inf_le_right r hr.symm)
      rw [map_mul] at key
      change lineValue _ h (P.characterLine.res inf_le_right (s j)) = _
      rw [← hr]
      refine (lineValue_smul _ h r _).trans
        ((congrArg (_ * ·) ((lineValue_map _ h inf_le_left (s i)).trans (hvi _))).trans ?_)
      refine Eq.trans ?_ (key.symm.trans ?_)
      · refine congrArg₂ (· * ·) ?_ ?_
        · simp only [hbi]
          exact (ConcreteCategory.congr_hom
            (Scheme.Hom.appLE_comp_appLE e.left b.left V (b.left ⁻¹ᵁ V) ⊤ le_rfl hle) r).symm
        · exact (ConcreteCategory.congr_hom (e.left.map_appLE hle
            (homOfLE (b.left.preimage_mono (inf_le_left : V ≤ U i))).op) (v i)).symm
      · exact ConcreteCategory.congr_hom (e.left.map_appLE hle
          (homOfLE (b.left.preimage_mono (inf_le_right : V ≤ U j))).op) (v j)
    · exact (lineValue_map _ h inf_le_right (s j)).trans (hvj _)
  obtain ⟨q, hq, -⟩ := existsUnique_openOver_glue hWc p hagree
  have hqb : q ≫ P.proj = b := openOver_hom_ext hWc fun i => by
    rw [← Category.assoc, hq, (hp i).1]
  have hqv : ∀ i h, lineValue q (W := b.left ⁻¹ᵁ U i) h (s i) = v i := fun i h => by
    refine injective_appLE_openι ?_
    refine ((lineValue_comp (openι (W i)) q h (hin i) (s i)).symm.trans ?_)
    rw [lineValue_congr (hq i)]
    exact (hp i).2 _
  refine ⟨q, ⟨hqb, hqv⟩, fun q' ⟨hq'b, hq'v⟩ => ?_⟩
  subst hqb
  exact (point_ext hU hs hq'b.symm fun i h₁ h₂ => (hqv i h₁).trans (hq'v i h₂).symm).symm

/-- A map of torsors preserves generators. -/
theorem isUnit_lineFun_bundleComparison {f : Y' ⟶ Y}
    {Q : SchemeTorsor (multiplicativeGroup k) Y'} (m : MapOver f Q P) {U : Y.left.Opens}
    {s : Γ(P.characterLine, U)} (hs : IsGenerator P.characterLine s) :
    IsUnit (Q.lineFun ((bundleComparison m (FDComod.character k (1 : ℤ))).app U s)) := by
  rw [lineFun_bundleComparison]
  exact (P.isUnit_lineFun hs).map _

/-- **Maps of torsors are given by the images of generators of the line.** -/
theorem existsUnique_mapOver (hU : IsOpenCover U) {s : ∀ i, Γ(P.characterLine, U i)}
    (hs : ∀ i, IsGenerator P.characterLine (s i)) {f : Y' ⟶ Y}
    {Q : SchemeTorsor (multiplicativeGroup k) Y'}
    (w : ∀ i, Γ(Q.characterLine, f.left ⁻¹ᵁ U i)) (hw : ∀ i, IsUnit (Q.lineFun (w i)))
    (hcompat : ∀ (i j : I) (V : Y.left.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (r : Γ(Y.left, V)),
      P.characterLine.res hj (s j) = r • P.characterLine.res hi (s i) →
        Q.characterLine.res (f.left.preimage_mono hj) (w j) =
          f.left.appLE V _ le_rfl r • Q.characterLine.res (f.left.preimage_mono hi) (w i)) :
    ∃! m : MapOver f Q P,
      ∀ i, (bundleComparison m (FDComod.character k (1 : ℤ))).app (U i) (s i) = w i := by
  have hv : ∀ i, IsUnit (lineValue (𝟙 Q.tot)
      (W := (Q.proj ≫ f).left ⁻¹ᵁ U i) (le_of_eq (by simp)) (w i)) := fun i =>
    (hw i).map ((𝟙 Q.tot : Q.tot ⟶ Q.tot).left.appLE (Q.proj.left ⁻¹ᵁ f.left ⁻¹ᵁ U i)
      ((Q.proj ≫ f).left ⁻¹ᵁ U i) _).hom
  obtain ⟨q, ⟨hqb, hqv⟩, hquniq⟩ := existsUnique_point hU hs (Q.proj ≫ f) _ hv
    fun i j V hi hj r hr => by
    have e := congrArg (lineValue (𝟙 Q.tot) (U := f.left ⁻¹ᵁ V)
      (W := (Q.proj ≫ f).left ⁻¹ᵁ V) (le_of_eq (by simp))) (hcompat i j V hi hj r hr)
    rw [lineValue_smul, Scheme.Modules.res, Scheme.Modules.res, lineValue_map,
      lineValue_map] at e
    rw [map_lineValue, map_lineValue]
    refine e.trans (congrArg (· * _) ?_)
    simp only [Category.id_comp]
    exact ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE Q.proj.left f.left V (f.left ⁻¹ᵁ V) _ le_rfl _) r
  have hval : ∀ {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ Q.tot) (i) (W : T.left.Opens)
      (h : W ≤ ((a ≫ q) ≫ P.proj).left ⁻¹ᵁ U i)
      (h' : W ≤ (a ≫ Q.proj).left ⁻¹ᵁ f.left ⁻¹ᵁ U i),
      lineValue (a ≫ q) h (s i) = lineValue a h' (w i) := fun a i W h h' => by
    refine (lineValue_comp a q (W := (Q.proj ≫ f).left ⁻¹ᵁ U i) (hqb.symm ▸ le_rfl) h'
      (s i)).trans ?_
    rw [hqv]
    refine (lineValue_comp a (𝟙 Q.tot) (W := (Q.proj ≫ f).left ⁻¹ᵁ U i) _ h' (w i)).symm.trans ?_
    exact lineValue_congr (Category.comp_id a) _ _
  have hact : Q.act ≫ q = lift (fst Q.tot _ ≫ q) (snd Q.tot _) ≫ P.act := by
    refine point_ext hU hs ?_ fun i h₁ h₂ => ?_
    · simp [hqb, P.act_proj, reassoc_of% Q.act_proj]
    · let W := ((Q.act ≫ q) ≫ P.proj).left ⁻¹ᵁ U i
      have hW : W ≤ (Q.act ≫ Q.proj).left ⁻¹ᵁ f.left ⁻¹ᵁ U i := le_of_eq (by
        change ((Q.act ≫ q) ≫ P.proj).left ⁻¹ᵁ U i = ((Q.act ≫ Q.proj) ≫ f).left ⁻¹ᵁ U i
        rw [Category.assoc, hqb, Category.assoc])
      have hW' : W ≤ (fst Q.tot (multiplicativeGroup k) ≫ Q.proj).left ⁻¹ᵁ f.left ⁻¹ᵁ U i := by
        rw [← Q.act_proj]
        exact hW
      have hWq : W ≤ ((fst Q.tot (multiplicativeGroup k) ≫ q) ≫ P.proj).left ⁻¹ᵁ U i := le_of_eq (by
        change ((Q.act ≫ q) ≫ P.proj).left ⁻¹ᵁ U i = _
        rw [Category.assoc, hqb, reassoc_of% Q.act_proj, Category.assoc, hqb])
      have hlift : lift (fst Q.tot (multiplicativeGroup k)) (snd Q.tot _) ≫ Q.act = Q.act := by simp
      refine ((MultiplicativePoint.isUnit_coordinate (snd Q.tot (multiplicativeGroup k))).map
        ((Q.tot ⊗ multiplicativeGroup k).left.presheaf.map
          (homOfLE (le_top : W ≤ ⊤)).op).hom).mul_right_cancel ?_
      refine Eq.trans ?_ (lineValue_act (fst Q.tot _ ≫ q) (snd Q.tot _) hWq h₂ (s i)).symm
      rw [hval Q.act i W h₁ hW, hval (fst Q.tot _) i W hWq hW']
      refine Eq.trans ?_ (lineValue_act (fst Q.tot _) (snd Q.tot _) hW' (by rw [hlift]; exact hW)
        (w i))
      exact congrArg (· * _) (lineValue_congr hlift.symm _ _)
  let m : MapOver f Q P := ⟨q, isPullback_of_equivariant q hqb hact, hact⟩
  refine ⟨m, fun i => ?_, fun m' hm' => ?_⟩
  · apply Q.lineFun_injective
    refine (lineValue_id (P := Q) (U := f.left ⁻¹ᵁ U i) (le_of_eq (by simp)) _).symm.trans
      (Eq.trans ?_ (lineValue_id (P := Q) (U := f.left ⁻¹ᵁ U i) (le_of_eq (by simp)) (w i)))
    refine (lineValue_comp_mapOver m (𝟙 Q.tot) (U := U i)
      (W := (Q.proj ≫ f).left ⁻¹ᵁ U i) (le_of_eq (by simp))
      (le_of_eq (by simp [m, hqb])) (s i)).symm.trans ?_
    exact hval (𝟙 Q.tot) i _ _ _
  · refine MapOver.ext (hquniq _ ⟨m'.isPullback.w, fun i h => ?_⟩)
    rw [← hm' i]
    refine Eq.trans ?_ (lineValue_comp_mapOver m' (𝟙 Q.tot) (U := U i)
      (W := (Q.proj ≫ f).left ⁻¹ᵁ U i) (le_of_eq (by simp))
      (by rw [Category.id_comp]; exact h) (s i))
    exact lineValue_congr (Category.id_comp _).symm _ _

/-- The line has generators near every point. -/
theorem exists_generators (P : SchemeTorsor (multiplicativeGroup k) Y) :
    ∃ (U : Y.left → Y.left.Opens) (s : ∀ y, Γ(P.characterLine, U y)),
      IsOpenCover U ∧ (∀ y, y ∈ U y) ∧ ∀ y, IsGenerator P.characterLine (s y) := by
  choose U s hy hs _ using P.exists_isUnit_lineFun
  exact ⟨U, s, top_le_iff.1 fun y _ => Opens.mem_iSup.2 ⟨y, hy y⟩, hy, hs⟩

/-- **Maps of torsors with the same effect on generators are equal.** -/
theorem mapOver_ext (hU : IsOpenCover U) {s : ∀ i, Γ(P.characterLine, U i)}
    (hs : ∀ i, IsGenerator P.characterLine (s i)) {f : Y' ⟶ Y}
    {Q : SchemeTorsor (multiplicativeGroup k) Y'} {m m' : MapOver f Q P}
    (h : ∀ i, (bundleComparison m (FDComod.character k (1 : ℤ))).app (U i) (s i) =
      (bundleComparison m' (FDComod.character k (1 : ℤ))).app (U i) (s i)) : m = m' := by
  refine (existsUnique_mapOver hU hs _
    (fun i => isUnit_lineFun_bundleComparison m (hs i)) fun i j V hi hj r hr => ?_).unique
      (fun _ => rfl) fun i => (h i).symm
  let c := bundleComparison m (FDComod.character k (1 : ℤ))
  have e : ∀ {W W' : Y.left.Opens} (l : W' ≤ W) (t : Γ(P.characterLine, W)),
      c.app W' (P.characterLine.res l t) =
        Q.characterLine.res (f.left.preimage_mono l) (c.app W t) := fun l t =>
    ConcreteCategory.congr_hom (c.mapPresheaf.naturality (homOfLE l).op) t
  rw [← e hj (s j), ← e hi (s i), hr, Scheme.Modules.Hom.app_smul]
  rw [← Scheme.Hom.app_eq_appLE]
  rfl

end AlgebraicGeometry.SchemeTorsor

end
