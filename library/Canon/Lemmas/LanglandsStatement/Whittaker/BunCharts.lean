import Canon.ClassicalLanglands.AlgebraicStack
import Canon.ClassicalLanglands.Bun
import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.AlgebraicGeometry.SmoothLifting
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth affine charts of the stack of bundles on algebras

When the stack of families of bundles has affine diagonal and is smooth of some dimension, affine
opens of its atlas give bundles over smooth algebras from which every bundle over an algebra
receives a map locally for smooth maps of algebras, and which lift along square-zero thickenings:
over a test algebra the fibre product of such a chart with a bundle is smooth, and separated as it
is a monomorphism into the affine scheme of isomorphisms.

## Main results

* `ClassicalLanglands.exists_smooth_bunCharts`: the charts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

namespace ClassicalLanglands

/-- Every point of a scheme over an affine base lies in an open subscheme that is the spectrum of
an algebra. -/
theorem exists_algSpec_openImmersion {K : CommRingCat.{u}} (U : Over (Spec K)) (u : U.left) :
    ∃ (A : CommAlgCat.{u} K) (j : (algSpec K).obj (op A) ⟶ U),
      IsOpenImmersion j.left ∧ u ∈ Set.range j.left := by
  let 𝒰 := U.left.affineOpenCover
  let i := 𝒰.idx u
  let φ : K ⟶ 𝒰.X i := Spec.preimage (𝒰.f i ≫ U.hom)
  exact ⟨(commAlgCatEquivUnder K).inverse.obj (Under.mk φ),
    Over.homMk (𝒰.f i) (Spec.map_preimage _).symm, 𝒰.map_prop i, 𝒰.covers u⟩

/-- A point over an algebra as a family over its spectrum. -/
abbrev BunPoint.family {K : CommRingCat.{u}} {X G : Over (Spec K)} [GrpObj G] (A : BunPoint X G) :
    Bun X G :=
  ⟨(algSpec K).obj (op A.algebra), A.torsor⟩

/-- A morphism of points over algebras as a map of families, in the other direction. -/
abbrev BunPoint.familyMap {K : CommRingCat.{u}} {X G : Over (Spec K)} [GrpObj G]
    {A D : BunPoint X G} (m : A ⟶ D) : D.family ⟶ A.family :=
  ⟨(algSpec K).map m.map.op, m.torsor⟩

/-- A map of families over affine test schemes is one of points over algebras. -/
theorem BunPoint.exists_familyMap_eq {K : CommRingCat.{u}} {X G : Over (Spec K)} [GrpObj G]
    {A D : BunPoint X G} (f : D.family ⟶ A.family) :
    ∃ m : A ⟶ D, BunPoint.familyMap m = f := by
  obtain ⟨b, t⟩ := f
  obtain ⟨g, rfl⟩ := (algSpec K).map_surjective b
  exact ⟨⟨g.unop, t⟩, rfl⟩

/-- A composite of points over algebras is determined by the composite of the maps of families. -/
theorem BunPoint.comp_eq_of_familyMap {K : CommRingCat.{u}} {X G : Over (Spec K)} [GrpObj G]
    {A B D : BunPoint X G} (m : A ⟶ B) (n : B ⟶ D) (f : A ⟶ D)
    (h : BunPoint.familyMap n ≫ BunPoint.familyMap m = BunPoint.familyMap f) : m ≫ n = f :=
  BunPoint.Hom.ext (by
    have h₁ : (algSpec K).map n.map.op ≫ (algSpec K).map m.map.op = (algSpec K).map f.map.op :=
      congrArg Bun.Hom.base h
    rw [← (algSpec K).map_comp] at h₁
    exact Quiver.Hom.op_inj ((algSpec K).map_injective h₁))
    (by
    have h₂ : n.torsor.hom ≫ m.torsor.hom = f.torsor.hom :=
      congrArg (fun e : D.family ⟶ A.family => e.map.hom) h
    exact h₂)

/-- A map of test schemes through which the map under a map of families factors gives a map of
families through it. -/
theorem Bun.exists_factor {B : Scheme.{u}} {X G : Over B} [GrpObj G] {a b c : Bun X G} (f : b ⟶ c)
    (g : a ⟶ c) (l : a.base ⟶ b.base) (h : l ≫ f.base = g.base) :
    ∃ m : a ⟶ b, m.base = l ∧ m ≫ f = g := by
  have w : (X ◁ l) ≫ (X ◁ f.base) = X ◁ g.base := by rw [← h, MonoidalCategory.whiskerLeft_comp]
  exact ⟨{ base := l, map := f.map.lift g.map _ w }, rfl,
    Bun.Hom.ext' h (SchemeTorsor.MapOver.lift_hom_fst f.map g.map _ w)⟩

/-- Maps of families into the source of a map are determined by their maps of test schemes and
their composites with it. -/
theorem Bun.hom_ext_of_factor {B : Scheme.{u}} {X G : Over B} [GrpObj G] {a b c : Bun X G}
    (f : b ⟶ c) {m n : a ⟶ b} (hb : m.base = n.base) (h : m ≫ f = n ≫ f) : m = n :=
  Bun.Hom.ext' hb (f.map.isPullback.hom_ext (congrArg (fun z => z.map.hom) h)
    (by rw [m.map.isPullback.w, n.map.isPullback.w, hb]))

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- An affine open of an atlas lifts along square-zero thickenings when the diagonal is affine. -/
theorem hasInfinitesimalLifting_chart
    (hΔ : (Bun.toBase (C := X) (G := G)).HasSchematicDiagonal @IsAffineHom) {x : Bun X G}
    (hx : (Bun.toBase (C := X) (G := G)).IsSchematicAt (@Smooth ⊓ @Surjective) x)
    {A : CommAlgCat.{u} k} (j : (algSpec (CommRingCat.of k)).obj (op A) ⟶ x.base)
    [IsOpenImmersion j.left] :
    (bunStack X G).HasInfinitesimalLifting
      (⟨A, x.torsor.pullback (X ◁ j)⟩ : BunPoint X G) := by
  intro (t : BunPoint X G) (t₀ : BunPoint X G) (p : t ⟶ t₀) hs hz
    (f : (⟨A, x.torsor.pullback (X ◁ j)⟩ : BunPoint X G) ⟶ t₀)
  change Function.Surjective p.map.hom at hs
  change ∀ z w, p.map.hom z = 0 → p.map.hom w = 0 → z * w = 0 at hz
  let S := algSpec (CommRingCat.of k)
  let chartPoint : BunPoint X G := ⟨A, x.torsor.pullback (X ◁ j)⟩
  let chart : Bun X G := chartPoint.family
  let toX : chart ⟶ x := ⟨j, .ofPullback _ _⟩
  let P : t₀.family ⟶ t.family := BunPoint.familyMap p
  let f' : t₀.family ⟶ chart := BunPoint.familyMap f
  obtain ⟨c, φ, ψ, ⟨hlim⟩, hψ⟩ := hx t.family
  let z : t₀.family ⟶ c := hlim.lift (Limits.BinaryFan.mk (f' ≫ toX) P)
  have hzφ : z ≫ φ = f' ≫ toX := hlim.fac _ ⟨Limits.WalkingPair.left⟩
  have hzψ : z ≫ ψ = P := hlim.fac _ ⟨Limits.WalkingPair.right⟩
  -- the part of the fibre product over the chart
  let O : c.base.left.Opens := φ.base.left ⁻¹ᵁ j.left.opensRange
  let inc : Over.mk (O.ι ≫ c.base.hom) ⟶ c.base := Over.homMk O.ι rfl
  let toC : (⟨_, c.torsor.pullback (X ◁ inc)⟩ : Bun X G) ⟶ c := ⟨inc, .ofPullback _ _⟩
  have hrange : Set.range (inc ≫ φ.base).left ⊆ Set.range j.left := by
    rintro _ ⟨w, rfl⟩
    exact w.2
  let g : Over.mk (O.ι ≫ c.base.hom) ⟶ S.obj (op A) :=
    Over.homMk (IsOpenImmersion.lift j.left (inc ≫ φ.base).left hrange) (by
      rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w (inc ≫ φ.base))
  have hg : g ≫ j = inc ≫ φ.base :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac j.left (inc ≫ φ.base).left hrange)
  obtain ⟨n, hn, hnφ⟩ := Bun.exists_factor toX (toC ≫ φ) g hg
  -- it is a monomorphism into an affine scheme of isomorphisms
  let fs : S.obj (op A) ⊗ S.obj (op t.algebra) ⟶ chart.base := fst _ _
  let sn : S.obj (op A) ⊗ S.obj (op t.algebra) ⟶ t.family.base := snd _ _
  let a : Bun X G := ⟨_, chart.torsor.pullback (X ◁ fs)⟩
  let a' : Bun X G := ⟨_, t.family.torsor.pullback (X ◁ sn)⟩
  let πa : a ⟶ chart := ⟨fs, .ofPullback _ _⟩
  let πa' : a' ⟶ t.family := ⟨sn, .ofPullback _ _⟩
  obtain ⟨c', φ', ψ', -, haff, hu⟩ := hΔ a a' rfl
  obtain ⟨na, hna, hnaπ⟩ := Bun.exists_factor πa n (lift g (inc ≫ ψ.base))
    ((lift_fst g (inc ≫ ψ.base)).trans hn.symm)
  obtain ⟨na', hna', hnaπ'⟩ := Bun.exists_factor πa' (toC ≫ ψ) (lift g (inc ≫ ψ.base))
    (lift_snd g (inc ≫ ψ.base))
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := hu _ na na'
    ((Category.comp_id _).trans (hna.trans hna'.symm))
  let θ : c' ⟶ c := hlim.lift (Limits.BinaryFan.mk (φ' ≫ πa ≫ toX) (ψ' ≫ πa'))
  have hθ : χ ≫ θ = toC := by
    refine Limits.BinaryFan.IsLimit.hom_ext hlim ?_ ?_
    · change (χ ≫ θ) ≫ φ = toC ≫ φ
      rw [Category.assoc, show θ ≫ φ = φ' ≫ πa ≫ toX from hlim.fac _ ⟨Limits.WalkingPair.left⟩,
        ← Category.assoc, hχ, ← Category.assoc, hnaπ, hnφ]
    · change (χ ≫ θ) ≫ ψ = toC ≫ ψ
      rw [Category.assoc, show θ ≫ ψ = ψ' ≫ πa' from hlim.fac _ ⟨Limits.WalkingPair.right⟩,
        ← Category.assoc, hχ', hnaπ']
  have : Mono χ.base.left := by
    have h : χ.base.left ≫ θ.base.left = O.ι :=
      congrArg (fun m : (⟨_, c.torsor.pullback (X ◁ inc)⟩ : Bun X G) ⟶ c => m.base.left) hθ
    exact mono_of_mono_fac h
  have : IsAffine (S.obj (op A) ⊗ S.obj (op t.algebra)).left :=
    inferInstanceAs (IsAffine (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k t.algebra)))))
  have : IsAffineHom φ'.base.left := haff
  have : IsAffine c'.base.left := isAffine_of_isAffineHom φ'.base.left
  have : IsSeparated (inc.left ≫ ψ.base.left) := by
    have h : χ.base.left ≫ (ψ' ≫ πa').base.left = inc.left ≫ ψ.base.left :=
      congrArg (fun m : (⟨_, c.torsor.pullback (X ◁ inc)⟩ : Bun X G) ⟶ t.family => m.base.left)
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ πa') hχ')).trans hnaπ')
    rw [← h]
    infer_instance
  have : Smooth ψ.base.left := hψ.1
  have : Smooth (inc.left ≫ ψ.base.left) := inferInstanceAs (Smooth (O.ι ≫ ψ.base.left))
  -- lift the point of the fibre product
  have hz₀ : Set.range z.base.left ⊆ Set.range inc.left := by
    rintro _ ⟨w, rfl⟩
    change z.base.left w ∈ Set.range O.ι
    rw [Scheme.Opens.range_ι]
    exact ⟨f'.base.left w,
      (congrArg (fun m : t₀.family ⟶ x => m.base.left w) hzφ).symm⟩
  have : IsOpenImmersion inc.left := inferInstanceAs (IsOpenImmersion O.ι)
  obtain ⟨l, hl, hlψ⟩ := Smooth.exists_lift_of_surjective (inc.left ≫ ψ.base.left)
    (CommRingCat.ofHom p.map.hom.toRingHom) hs
    ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun z hz' w hw =>
      Ideal.mem_bot.2 (hz z w hz' hw)))⟩
    (IsOpenImmersion.lift inc.left z.base.left hz₀) (𝟙 _)
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ψ.base.left) (IsOpenImmersion.lift_fac inc.left z.base.left hz₀))).trans
      ((congrArg (fun m : t₀.family ⟶ t.family => m.base.left) hzψ).trans
        (Category.comp_id _).symm))
  let L : t.family.base ⟶ c.base := Over.homMk (l ≫ inc.left)
    ((congrArg ((l ≫ inc.left) ≫ ·) (Over.w ψ.base).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.family.base.hom)
        ((Category.assoc _ _ _).trans hlψ)).trans (Category.id_comp _))))
  obtain ⟨m, hm, hmψ⟩ := Bun.exists_factor ψ (𝟙 t.family) L
    (Over.OverMorphism.ext ((Category.assoc _ _ _).trans hlψ))
  have hPm : P ≫ m = z := by
    refine Bun.hom_ext_of_factor ψ (Over.OverMorphism.ext ?_) ?_
    · change P.base.left ≫ m.base.left = z.base.left
      rw [hm]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ inc.left) hl)).trans
        (IsOpenImmersion.lift_fac _ _ _)
    · rw [Category.assoc, hmψ, Category.comp_id, hzψ]
  have hrange' : Set.range (m ≫ φ).base.left ⊆ Set.range j.left := by
    rintro _ ⟨w, rfl⟩
    change φ.base.left (m.base.left w) ∈ _
    rw [hm]
    exact (l w).2
  let g' : t.family.base ⟶ S.obj (op A) :=
    Over.homMk (IsOpenImmersion.lift j.left (m ≫ φ).base.left hrange') (by
      rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w (m ≫ φ).base)
  have hg' : g' ≫ j = (m ≫ φ).base :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac j.left (m ≫ φ).base.left hrange')
  obtain ⟨e, -, heX⟩ := Bun.exists_factor toX (m ≫ φ) g' hg'
  obtain ⟨γ, hγ⟩ := BunPoint.exists_familyMap_eq (A := chartPoint) (D := t) e
  have key : P ≫ e = f' := by
    have h : (P ≫ e) ≫ toX = f' ≫ toX := by
      rw [Category.assoc, heX, ← Category.assoc, hPm, hzφ]
    refine Bun.hom_ext_of_factor toX (Over.OverMorphism.ext ?_) h
    rw [← cancel_mono j.left]
    exact congrArg (fun m : t₀.family ⟶ x => m.base.left) h
  exact ⟨γ, BunPoint.comp_eq_of_familyMap γ p f ((congrArg (P ≫ ·) hγ).trans key)⟩

/-- **Charts of the stack of bundles.** If the stack of families of bundles is smooth of some
dimension, there are bundles over smooth algebras from which every bundle over an algebra receives
a map locally for smooth maps of algebras and which lift along square-zero thickenings. -/
theorem exists_smooth_bunCharts {d : ℤ}
    (hΔ : (Bun.toBase (C := X) (G := G)).HasSchematicDiagonal @IsAffineHom)
    (h : (Bun.toBase (C := X) (G := G)).IsSmoothOfDimension d) :
    ∃ (ι : Type u) (a : ι → BunPoint X G), (∀ i, Algebra.Smooth k (a i).algebra) ∧
      (∀ i, (bunStack X G).HasInfinitesimalLifting (a i)) ∧
      ∀ b, (bunStack X G).IsLocallyReached RingHom.Smooth a b := by
  obtain ⟨x, hx, hloc⟩ := h
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  choose A j hj hmem using exists_algSpec_openImmersion x.base
  -- the atlas is smooth over the base
  have hsm : Smooth x.base.hom := by
    choose x' l r n hl hu _ hn _ using hloc
    change Smooth (Bun.toBase.obj x).hom
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
      (Scheme.Cover.mkOfCovers (Bun.toBase.obj x).left _
        (fun u => (Bun.toBase.map (l u)).left) (fun u => ⟨u, hu u⟩) hl)]
    intro u
    change Smooth ((Bun.toBase.map (l u)).left ≫ (Bun.toBase.obj x).hom)
    rw [Over.w (Bun.toBase.map (l u))]
    exact (hn u).smooth
  refine ⟨x.base.left, fun u => ⟨A u, x.torsor.pullback (X ◁ j u)⟩, fun u => ?_,
    fun u => ?_, fun b q => ?_⟩
  · have : Smooth ((algSpec (CommRingCat.of k)).obj (op (A u))).hom := by
      rw [← Over.w (j u)]
      infer_instance
    exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this)
  · have := hj u
    exact hasInfinitesimalLifting_chart hΔ hx (j u)
  obtain ⟨c, φ, ψ, -, hψ⟩ :=
    hx ⟨(algSpec (CommRingCat.of k)).obj (op b.algebra), b.torsor⟩
  obtain ⟨s, hs⟩ := hψ.2.surj q
  let u : x.base.left := φ.base.left s
  let O : c.base.left.Opens := φ.base.left ⁻¹ᵁ (j u).left.opensRange
  obtain ⟨S, l, hl, t, ht⟩ :=
    exists_algSpec_openImmersion (Over.mk (O.ι ≫ c.base.hom)) (⟨s, hmem u⟩ : O)
  let l' : (algSpec (CommRingCat.of k)).obj (op S) ⟶ c.base :=
    l ≫ Over.homMk (U := Over.mk (O.ι ≫ c.base.hom)) (V := c.base) O.ι rfl
  let c' : BunPoint X G := ⟨S, c.torsor.pullback (X ◁ l')⟩
  let toC : c'.family ⟶ c := ⟨l', .ofPullback _ _⟩
  -- the map from the bundle
  obtain ⟨m, hm⟩ := BunPoint.exists_familyMap_eq (A := b) (D := c') (toC ≫ ψ)
  replace hm : (algSpec (CommRingCat.of k)).map m.map.op = (toC ≫ ψ).base :=
    congrArg Bun.Hom.base hm
  -- the map from the chart
  have hrange : Set.range (l' ≫ φ.base).left ⊆ Set.range (j u).left := by
    rintro _ ⟨z, rfl⟩
    exact (l.left z).2
  let g : (algSpec (CommRingCat.of k)).obj (op S) ⟶ (algSpec (CommRingCat.of k)).obj (op (A u)) :=
    Over.homMk (IsOpenImmersion.lift (j u).left (l' ≫ φ.base).left hrange) (by
      rw [← Over.w (j u), ← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w (l' ≫ φ.base))
  have hg : g ≫ j u = l' ≫ φ.base :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac (j u).left (l' ≫ φ.base).left hrange)
  obtain ⟨n, -⟩ := BunPoint.exists_familyMap_eq
    (A := ⟨A u, x.torsor.pullback (X ◁ j u)⟩) (D := c')
    ⟨g, (SchemeTorsor.MapOver.ofPullback x.torsor (X ◁ j u)).lift (toC ≫ φ).map _
      (by rw [← MonoidalCategory.whiskerLeft_comp, hg]; rfl)⟩
  refine ⟨c', m, ?_, ?_, u, ⟨n⟩⟩
  · have hleft : Smooth ((algSpec (CommRingCat.of k)).map m.map.op).left := by
      rw [hm]
      have : Smooth ψ.base.left := hψ.1
      have : IsOpenImmersion l'.left := inferInstanceAs (IsOpenImmersion (l.left ≫ O.ι))
      have : Smooth l'.left := inferInstance
      exact inferInstanceAs (Smooth (l'.left ≫ ψ.base.left))
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 hleft
  · refine ⟨t, ?_⟩
    change ((algSpec (CommRingCat.of k)).map m.map.op).left t = q
    rw [hm]
    change ψ.base.left (O.ι (l.left t)) = q
    rw [ht]
    exact hs

end ClassicalLanglands

end
