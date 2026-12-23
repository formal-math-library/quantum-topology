import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp

/-!
# Natural universal families determine their objects

Two functors with families of classes that are natural and universal for the same sets of families
are naturally isomorphic.

## Main definitions

* `LanglandsSatake.HasClassComparison`

## Main results

* `LanglandsSatake.nonempty_iso_of_universal_families`
* `LanglandsSatake.bijOn_gradedPre_of_bijective_map`
* `LanglandsSatake.exists_comparison_of_universal_families`
* `LanglandsSatake.hasClassComparison_of_universal`
-/

universe e v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Abelian

noncomputable section

namespace LanglandsSatake

variable {J : Type u₁} [Category.{v₁} J] {D : Type u₂} [Category.{v₂} D] {A : Type u₃}
  [Category.{v₃} A] [Abelian A] [HasExt.{e} A]
  {F : D ⥤ A} {N : J ⥤ A} (K : ∀ (j : J) (Z : D), Set (∀ n, Ext (F.obj Z) (N.obj j) n))
  {T T' : J ⥤ D} (ψ : ∀ j n, Ext (F.obj (T.obj j)) (N.obj j) n)
  (ψ' : ∀ j n, Ext (F.obj (T'.obj j)) (N.obj j) n)

/-- **Natural universal families of the same classes have naturally isomorphic objects.** -/
theorem nonempty_iso_of_universal_families
    (hψ : ∀ j Z, Set.BijOn (fun f : Z ⟶ T.obj j => gradedPre (F.map f) (ψ j)) Set.univ (K j Z))
    (hψ' : ∀ j Z, Set.BijOn (fun f : Z ⟶ T'.obj j => gradedPre (F.map f) (ψ' j)) Set.univ (K j Z))
    (hnat : ∀ {i j : J} (g : i ⟶ j),
      gradedPre (F.map (T.map g)) (ψ j) = gradedPost (ψ i) (N.map g))
    (hnat' : ∀ {i j : J} (g : i ⟶ j),
      gradedPre (F.map (T'.map g)) (ψ' j) = gradedPost (ψ' i) (N.map g)) :
    Nonempty (T ≅ T') := by
  have self : ∀ j, ψ j ∈ K j (T.obj j) := fun j => by
    simpa [gradedPre_id] using (hψ j (T.obj j)).mapsTo (Set.mem_univ (𝟙 _))
  have self' : ∀ j, ψ' j ∈ K j (T'.obj j) := fun j => by
    simpa [gradedPre_id] using (hψ' j (T'.obj j)).mapsTo (Set.mem_univ (𝟙 _))
  choose a _ ha using fun j => (hψ' j (T.obj j)).surjOn (self j)
  choose b _ hb using fun j => (hψ j (T'.obj j)).surjOn (self' j)
  dsimp only at ha hb
  refine ⟨NatIso.ofComponents (fun j => ⟨a j, b j, ?_, ?_⟩) fun {i j} g => ?_⟩
  · refine (hψ j _).injOn trivial trivial ?_
    rw [F.map_comp, ← gradedPre_gradedPre, hb, ha, F.map_id, gradedPre_id]
  · refine (hψ' j _).injOn trivial trivial ?_
    rw [F.map_comp, ← gradedPre_gradedPre, ha, hb, F.map_id, gradedPre_id]
  · refine (hψ' j _).injOn trivial trivial ?_
    dsimp only
    rw [F.map_comp, ← gradedPre_gradedPre, ha, hnat, F.map_comp, ← gradedPre_gradedPre, hnat',
      ← gradedPre_gradedPost, ha]

/-- A family universal among the images of a functor `G` that is bijective on the maps between two
objects is universal along `G`. -/
theorem bijOn_gradedPre_of_bijective_map {B : Type*} [Category B] {G : D ⥤ B} {F' : B ⥤ A} {Z V : D}
    {E : A} {z : ∀ n, Ext (F'.obj (G.obj V)) E n} {s : Set (∀ n, Ext (F'.obj (G.obj Z)) E n)}
    (h : Set.BijOn (fun g : G.obj Z ⟶ G.obj V => gradedPre (F'.map g) z) Set.univ s)
    (hG : Function.Bijective fun f : Z ⟶ V => G.map f) :
    Set.BijOn (fun f : Z ⟶ V => gradedPre (F'.map (G.map f)) z) Set.univ s :=
  h.comp (Set.bijOn_univ.2 hG)

/-- **Comparison with a natural universal family.** Families of the classes have maps to the objects
of a natural family universal among the objects satisfying `S`: natural, and invertible for a
universal family. -/
theorem exists_comparison_of_universal_families (S : ObjectProperty D) (hS : ∀ j, S (T.obj j))
    (hψ : ∀ j Z, S Z →
      Set.BijOn (fun f : Z ⟶ T.obj j => gradedPre (F.map f) (ψ j)) Set.univ (K j Z))
    (hnat : ∀ {i j : J} (g : i ⟶ j),
      gradedPre (F.map (T.map g)) (ψ j) = gradedPost (ψ i) (N.map g)) :
    ∃ c : ∀ (j : J) (Z : D), S Z → ∀ x ∈ K j Z, (Z ⟶ T.obj j),
      (∀ j Z (hZ : S Z) x (hx : x ∈ K j Z),
        (∀ W, S W → Set.BijOn (fun f : W ⟶ Z => gradedPre (F.map f) x) Set.univ (K j W)) →
          IsIso (c j Z hZ x hx)) ∧
      ∀ {i j : J} (g : i ⟶ j) {Y Z : D} (hY : S Y) (hZ : S Z) (h : Y ⟶ Z) (x) (hx : x ∈ K i Y)
        (y) (hy : y ∈ K j Z), gradedPre (F.map h) y = gradedPost x (N.map g) →
          h ≫ c j Z hZ y hy = c i Y hY x hx ≫ T.map g := by
  choose c _ hc using fun j Z (hZ : S Z) x (hx : x ∈ K j Z) => (hψ j Z hZ).surjOn hx
  dsimp only at hc
  refine ⟨c, fun j Z hZ x hx hbij => ?_, fun {i j} g {Y Z} hY hZ h x hx y hy hxy => ?_⟩
  · have self : ψ j ∈ K j (T.obj j) := by
      simpa [gradedPre_id] using (hψ j _ (hS j)).mapsTo (Set.mem_univ (𝟙 _))
    obtain ⟨d, -, hd⟩ := (hbij _ (hS j)).surjOn self
    dsimp only at hd
    refine ⟨⟨d, (hbij _ hZ).injOn trivial trivial ?_, (hψ j _ (hS j)).injOn trivial trivial ?_⟩⟩
    all_goals rw [F.map_comp, ← gradedPre_gradedPre]
    · rw [hd, hc, F.map_id, gradedPre_id]
    · rw [hc, hd, F.map_id, gradedPre_id]
  · refine (hψ j _ hY).injOn trivial trivial ?_
    rw [F.map_comp, ← gradedPre_gradedPre, hc, hxy, F.map_comp, ← gradedPre_gradedPre, hnat,
      ← gradedPre_gradedPost, hc]

variable {A₁ A₂ B₁ B₂ B E' : Type*} [Category A₁] [Category A₂] [Category B₁] [Category B₂]
  [Category B] [Category E'] {P : ObjectProperty A₁} {P' : ObjectProperty A₂} {L₁ : A₁ ⥤ B₁}
  {L₂ : A₂ ⥤ B₂} {X : B₁ ⥤ B₂ ⥤ A} {Q : A₁ ⥤ A₂ ⥤ E'} {G : D ⥤ E'} {L : D ⥤ B} {F' : B ⥤ A}

variable (P P' Q G) in
/-- Classes `K M M' Z` on the objects `Z` of `S` have maps `G Z ⟶ Q M M'`, natural in the classes,
and invertible for the universal ones, for `M` in `P` and `M'` in `P'`. -/
def HasClassComparison
    (K : ∀ (M : A₁) (M' : A₂) (Z : D),
      Set (∀ n, Ext (F'.obj (L.obj Z)) ((X.obj (L₁.obj M)).obj (L₂.obj M')) n))
    (S : ObjectProperty D) : Prop :=
    ∃ c : ∀ M M', P M → P' M' → ∀ (Z : D), S Z → ∀ x ∈ K M M' Z,
        (G.obj Z ⟶ (Q.obj M).obj M'),
      (∀ M M' (hM : P M) (hM' : P' M') Z (hZ : S Z) x (hx : x ∈ K M M' Z),
        (∀ W, S W → Set.BijOn (fun f : W ⟶ Z => gradedPre (F'.map (L.map f)) x) Set.univ
          (K M M' W)) → IsIso (c M M' hM hM' Z hZ x hx)) ∧
      ∀ {M N M' N'} (hM : P M) (hN : P N) (hM' : P' M') (hN' : P' N') (u : M ⟶ N) (v : M' ⟶ N')
        {Y Z : D} (hY : S Y) (hZ : S Z) (h : Y ⟶ Z) (x) (hx : x ∈ K M M' Y) (y)
        (hy : y ∈ K N N' Z),
        gradedPre (F'.map (L.map h)) y =
            gradedPost x ((X.map (L₁.map u)).app _ ≫ (X.obj _).map (L₂.map v)) →
          G.map h ≫ c N N' hN hN' Z hZ y hy =
            c M M' hM hM' Y hY x hx ≫ (Q.map u).app _ ≫ (Q.obj _).map v

/-- **Comparison with a functor of two variables.** Let `P` and `P'` be properties, `Q` a functor of
two variables with values in the image of `G` on them, and let `H (Q M M')` carry a natural
family of
classes `F (L _) ⟶ X M M'` universal among the objects satisfying `S`. Then such classes on `T` give
maps `G T ⟶ Q M M'`, natural, and invertible for universal classes. -/
theorem hasClassComparison_of_universal {H : E' ⥤ D}
    {R : P.FullSubcategory × P'.FullSubcategory ⥤ D}
    (K : ∀ (M : A₁) (M' : A₂) (Z : D),
      Set (∀ n, Ext (F'.obj (L.obj Z)) ((X.obj (L₁.obj M)).obj (L₂.obj M')) n))
    (s : Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
        (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙
      Functor.uncurry.obj Q ≅ R ⋙ G)
    (η : G ⋙ H ≅ 𝟭 D) (S : ObjectProperty D)
    (hS : ∀ x, S
      ((Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
        (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙
      Functor.uncurry.obj Q ⋙ H).obj x))
    (φ : ∀ x n, Ext
      (F'.obj (L.obj
        ((Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
          (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙
        Functor.uncurry.obj Q ⋙ H).obj x)))
      ((Functor.prod' ((CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι) ⋙ L₁)
          ((CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙ L₂) ⋙
        Functor.uncurry.obj X).obj x) n)
    (hφ : ∀ x Z, S Z → Set.BijOn
      (fun f : Z ⟶ _ => gradedPre (F'.map (L.map f)) (φ x)) Set.univ (K x.1.obj x.2.obj Z))
    (hnat : ∀ {x y} (g : x ⟶ y),
      gradedPre (F'.map (L.map
          ((Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
            (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙
          Functor.uncurry.obj Q ⋙ H).map g))) (φ y) =
        gradedPost (φ x)
          ((Functor.prod'
              ((CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι) ⋙ L₁)
              ((CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙ L₂) ⋙
            Functor.uncurry.obj X).map g)) :
    HasClassComparison P P' Q G K S := by
  let U := Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
    (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙ Functor.uncurry.obj Q
  let t : (U ⋙ H) ⋙ G ≅ U :=
    Functor.isoWhiskerRight (Functor.isoWhiskerRight s H ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ η ≪≫ Functor.rightUnitor _) G ≪≫ s.symm
  obtain ⟨c, hiso, hc⟩ := exists_comparison_of_universal_families (F := L ⋙ F') (T := U ⋙ H)
    (N := Functor.prod' ((CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι) ⋙ L₁)
        ((CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙ L₂) ⋙
      Functor.uncurry.obj X)
    (fun x Z => K x.1.obj x.2.obj Z) φ S hS hφ hnat
  let pair : ∀ M M', P M → P' M' → P.FullSubcategory × P'.FullSubcategory :=
    fun M M' hM hM' => (⟨M, hM⟩, ⟨M', hM'⟩)
  refine ⟨fun M M' hM hM' Z hZ x hx =>
    G.map (c (pair M M' hM hM') Z hZ x hx) ≫ t.hom.app (pair M M' hM hM'),
    fun M M' hM hM' Z hZ x hx huniv => ?_,
    fun {M N M' N'} hM hN hM' hN' u v {Y Z} hY hZ h x hx y hy e => ?_⟩
  · have := hiso (pair M M' hM hM') Z hZ x hx huniv
    infer_instance
  · let g : pair M M' hM hM' ⟶ pair N N' hN hN' := (ObjectProperty.homMk u, ObjectProperty.homMk v)
    rw [← Category.assoc, ← Functor.map_comp, hc g hY hZ h x hx y hy e, Functor.map_comp,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (t.hom.naturality g)

/-- A universal family is one of the classes on its object. -/
theorem mem_of_bijOn_gradedPre {Z : D} {E : A}
    {z : ∀ n, Ext (F'.obj (L.obj Z)) E n} {s : Set (∀ n, Ext (F'.obj (L.obj Z)) E n)}
    (h : Set.BijOn (fun f : Z ⟶ Z => gradedPre (F'.map (L.map f)) z) Set.univ s) : z ∈ s := by
  simpa [gradedPre_id] using h.mapsTo (Set.mem_univ (𝟙 Z))

end LanglandsSatake

end
