import Canon.Lemmas.InfinityCat.KanExtension.Cone
import Canon.Lemmas.InfinityCat.KanExtension.GlueFamily
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Colimit cones over a reflective full subcategory

Let `P` be a class of objects of `K` such that every object outside it has a reflection into it.
The reflections stay reflections in `K ⋆ [r]`, the vertices of `[r]` being added to the class.  So
inserting reflections shows that a cone on `K` is a colimit cone over an inner fibration exactly
when its restriction to the full subcategory on `P` is one, and that a colimit cone there extends
to one on `K` over any given image in the base and any given diagram on `K`.

## Main results

* `InfinityCat.Reflective.isColimitOver_iff`: colimit cones restrict and extend.
* `InfinityCat.Reflective.exists_isColimitOver_extension`: extension of colimit cones.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.NerveCone

namespace InfinityCat.Reflective

section Functors

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]

/-- A functor with values among the objects in the image of a fully faithful functor factors
through it. -/
theorem exists_comp_eq (F : B ⥤ C) [F.Full] [F.Faithful] (x : D ⥤ C)
    (h : ∀ i, ∃ b, F.obj b = x.obj i) : ∃ x' : D ⥤ B, x' ⋙ F = x := by
  choose b hb using h
  exact ⟨{ obj := b
           map := fun {i j} f ↦ F.preimage (eqToHom (hb i) ≫ x.map f ≫ eqToHom (hb j).symm)
           map_id := fun i ↦ F.map_injective (by simp)
           map_comp := fun f g ↦ F.map_injective (by simp) },
    CategoryTheory.Functor.ext hb (fun i j f ↦ by simp)⟩

variable {B' C' : Type*} [Category* B'] [Category* C'] (F : B ⥤ C) (G : B' ⥤ C')

instance [F.Full] [G.Full] : (Join.mapPair F G).Full where
  map_surjective {a b} f := by
    cases a <;> cases b
    · exact ⟨(Join.inclLeft B B').map (F.preimage f.down),
        ULift.ext _ _ (F.map_preimage f.down)⟩
    · exact ⟨Join.edge _ _, Subsingleton.elim (α := PUnit) _ _⟩
    · exact (Join.false_of_right_to_left f).elim
    · exact ⟨(Join.inclRight B B').map (G.preimage f.down),
        ULift.ext _ _ (G.map_preimage f.down)⟩

instance [F.Faithful] [G.Faithful] : (Join.mapPair F G).Faithful where
  map_injective {a b} f g h := by
    cases a <;> cases b
    · exact ULift.ext _ _ (F.map_injective (congrArg ULift.down h))
    · exact Subsingleton.elim (α := PUnit) _ _
    · exact (Join.false_of_right_to_left f).elim
    · exact ULift.ext _ _ (G.map_injective (congrArg ULift.down h))

/-- The pair of functors is injective on objects if both are. -/
theorem mapPair_obj_injective (hF : Function.Injective F.obj) (hG : Function.Injective G.obj) :
    Function.Injective (Join.mapPair F G).obj := by
  rintro (a | a) (b | b) h <;> simp only [Join.mapPair_obj_left, Join.mapPair_obj_right] at h
  · exact congrArg _ (hF (by injection h))
  · cases h
  · cases h
  · exact congrArg _ (hG (by injection h))

end Functors

variable {K : Type u} [Category.{v} K] {P : ObjectProperty K} {r n : ℕ}

/-- The class `P` together with the vertices of `[r]`. -/
def joinClass (P : ObjectProperty K) (r : ℕ) : Join K (Fin (r + 1)) → Prop
  | .left k => P k
  | .right _ => True

/-- Reflections into `P` are reflections into the class with the vertices. -/
theorem hasReflections_joinClass (hP : HasReflections P) (r : ℕ) :
    HasReflections (joinClass P r) := by
  rintro (k | l) he
  · obtain ⟨z, f, hf⟩ := hP k he
    refine ⟨.left z, (Join.inclLeft K _).map f, hf.mem, ?_⟩
    rintro (k' | l) hk' g
    · obtain ⟨m, hm, huniq⟩ := hf.existsUnique hk' g.down
      exact ⟨(Join.inclLeft K _).map m, ULift.ext _ _ hm,
        fun m' hm' ↦ ULift.ext _ _ (huniq m'.down (congrArg ULift.down hm'))⟩
    · exact ⟨Join.edge z l, Subsingleton.elim (α := PUnit) _ _,
        fun _ _ ↦ Subsingleton.elim (α := PUnit) _ _⟩
  · exact absurd trivial he

/-- A reflection of an outside object is not a vertex. -/
theorem exists_left_of_isReflection (hP : HasReflections P) {e z : Join K (Fin (r + 1))}
    {f : e ⟶ z} (he : ¬ joinClass P r e) (hf : IsReflection (joinClass P r) f) :
    ∃ k, z = .left k := by
  rcases e with k | l
  · obtain ⟨k', g, hg⟩ := hP k he
    obtain ⟨m, -⟩ := hf.existsUnique (z' := .left k') hg.mem ((Join.inclLeft K _).map g)
    rcases z with k | l
    · exact ⟨k, rfl⟩
    · exact (Join.false_of_right_to_left m).elim
  · exact absurd trivial he

/-- A simplicial subset that has the chains without vertices and is closed under inserting
objects of `K`. -/
structure IsLeftClosed (A : (nerve (Join K (Fin (r + 1)))).Subcomplex) : Prop where
  /-- the chains without vertices -/
  mem_of_left : ∀ {n : ℕ} (x : ComposableArrows (Join K (Fin (r + 1))) n),
    (∀ i, ∃ k, x.obj i = .left k) → (x : (nerve (Join K (Fin (r + 1)))) _⦋n⦌) ∈ A.obj (op ⦋n⦌)
  /-- closed under inserting objects of `K` -/
  mem_of_face : ∀ {n : ℕ} (y : ComposableArrows (Join K (Fin (r + 1))) (n + 1)) (j : Fin (n + 2))
    (k : K), y.obj j = .left k → (nerve (Join K (Fin (r + 1)))).δ j y ∈ A.obj (op ⦋n⦌) →
      (y : (nerve (Join K (Fin (r + 1)))) _⦋n + 1⦌) ∈ A.obj (op ⦋n + 1⦌)

/-- All chains. -/
theorem isLeftClosed_top :
    IsLeftClosed (⊤ : (nerve (Join K (Fin (r + 1)))).Subcomplex) :=
  ⟨fun _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- The chains missing a vertex. -/
theorem isLeftClosed_rim : IsLeftClosed (rim K r) where
  mem_of_left x h := ⟨0, fun i ↦ by
    obtain ⟨k, hk⟩ := h i
    rw [hk]; simp⟩
  mem_of_face y j k hk := fun ⟨l, hl⟩ ↦ ⟨l, fun i ↦ by
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · rw [hk]; simp
    · exact hl i⟩

instance : (inclZero K r).Full :=
  have : ((Functor.const (Fin 1)).obj (0 : Fin (r + 1))).Full :=
    ⟨fun _ ↦ ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩
  inferInstanceAs (Join.mapPair _ _).Full

instance : (inclZero K r).Faithful :=
  have : ((Functor.const (Fin 1)).obj (0 : Fin (r + 1))).Faithful :=
    ⟨fun _ ↦ Subsingleton.elim _ _⟩
  inferInstanceAs (Join.mapPair _ _).Faithful

/-- The chains of the cone at the vertex `0` are those that meet no other vertex. -/
theorem mem_range_inclZero (x : ComposableArrows (Join K (Fin (r + 1))) n) :
    (x : (nerve (Join K (Fin (r + 1)))) _⦋n⦌) ∈
        (Subcomplex.range (nerveMap (inclZero K r))).obj (op ⦋n⦌) ↔
      ∀ i l, x.obj i = .right l → l = 0 := by
  constructor
  · rintro ⟨x', rfl⟩ i l h
    have key : ∀ a, (inclZero K r).obj a = .right l → l = 0 := by
      rintro (a | b) e
      · cases e
      · exact (Join.right.inj e).symm
    exact key _ h
  · intro h
    refine exists_comp_eq (inclZero K r) x fun i ↦ ?_
    rcases hi : x.obj i with k | l
    · exact ⟨.left k, rfl⟩
    · exact ⟨.right 0, congrArg Join.right (h i l hi).symm⟩

/-- The cone at the vertex `0`. -/
theorem isLeftClosed_range_inclZero :
    IsLeftClosed (Subcomplex.range (nerveMap (inclZero K r))) where
  mem_of_left x h := (mem_range_inclZero x).2 fun i l hl ↦ by
    obtain ⟨k, hk⟩ := h i
    simp [hk] at hl
  mem_of_face y j k hk hy := (mem_range_inclZero y).2 fun i l hl ↦ by
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · simp [hk] at hl
    · exact (mem_range_inclZero _).1 hy i l hl

/-- The chains without vertices. -/
theorem isLeftClosed_range_inclLeft :
    IsLeftClosed (Subcomplex.range (nerveMap (Join.inclLeft K (Fin (r + 1))))) where
  mem_of_left x h := exists_comp_eq _ x fun i ↦ (h i).imp fun _ hk ↦ hk.symm
  mem_of_face y j k hk := fun ⟨z, hz⟩ ↦ exists_comp_eq _ y fun i ↦ by
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · exact ⟨k, hk.symm⟩
    · exact ⟨_, Functor.congr_obj hz i⟩

variable (P r) in
/-- The cone on the full subcategory on `P` in the cone on `K`. -/
def inclFull : Join P.FullSubcategory (Fin (r + 1)) ⥤ Join K (Fin (r + 1)) :=
  Join.mapPair P.ι (𝟭 _)

instance : (inclFull P r).Full := inferInstanceAs (Join.mapPair _ _).Full

instance : (inclFull P r).Faithful := inferInstanceAs (Join.mapPair _ _).Faithful

theorem inclFull_obj_injective : Function.Injective (inclFull P r).obj :=
  mapPair_obj_injective _ _ (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h) fun _ _ h ↦ h

/-- The objects of the smaller cone lie in the class. -/
theorem joinClass_inclFull_obj (a : Join P.FullSubcategory (Fin (r + 1))) :
    joinClass P r ((inclFull P r).obj a) := by
  rcases a with a | l
  · exact a.2
  · trivial

/-- A chain in the class comes from the smaller cone. -/
theorem exists_comp_inclFull_eq (x : ComposableArrows (Join K (Fin (r + 1))) n)
    (h : ∀ i, joinClass P r (x.obj i)) :
    ∃ x' : ComposableArrows (Join P.FullSubcategory (Fin (r + 1))) n, x' ⋙ inclFull P r = x := by
  refine exists_comp_eq _ x fun i ↦ ?_
  have hi := h i
  rcases hx : x.obj i with k | l
  · rw [hx] at hi
    exact ⟨.left ⟨k, hi⟩, rfl⟩
  · exact ⟨.right l, rfl⟩

/-- The cone at the vertex `0` commutes with the inclusions of the smaller cones. -/
theorem inclZero_comp_inclFull :
    inclZero P.FullSubcategory r ⋙ inclFull P r = inclFull P 0 ⋙ inclZero K r := by
  refine CategoryTheory.Functor.hext (fun a ↦ ?_) fun a b f ↦ ?_
  · rcases a with a | a <;> rfl
  · cases f <;> rfl

/-- The rims match along the inclusion of the smaller cone. -/
theorem inclFull_mem_rim_iff (x : ComposableArrows (Join P.FullSubcategory (Fin (r + 1))) n) :
    ((x ⋙ inclFull P r : ComposableArrows (Join K (Fin (r + 1))) n) :
        (nerve (Join K (Fin (r + 1)))) _⦋n⦌) ∈ (rim K r).obj (op ⦋n⦌) ↔
      (x : (nerve (Join P.FullSubcategory (Fin (r + 1)))) _⦋n⦌) ∈
        (rim P.FullSubcategory r).obj (op ⦋n⦌) := by
  refine exists_congr fun l ↦ forall_congr' fun i ↦ not_congr ?_
  exact (inclFull_obj_injective (P := P) (r := r)).eq_iff' rfl

/-- The union of chains closed under inserting objects of `K` and chains in the class is closed
under inserting reflections. -/
theorem isReflectClosed_sup (hP : HasReflections P)
    {A U T : (nerve (Join K (Fin (r + 1)))).Subcomplex} (hA : IsLeftClosed A) (hT : IsLeftClosed T)
    (hAT : A ≤ T) (hUT : U ≤ T)
    (hU : ∀ {n : ℕ} (x : ComposableArrows (Join K (Fin (r + 1))) n),
      (x : (nerve (Join K (Fin (r + 1)))) _⦋n⦌) ∈ U.obj (op ⦋n⦌) → ∀ i, joinClass P r (x.obj i))
    (hU' : ∀ {n : ℕ} (x : ComposableArrows (Join K (Fin (r + 1))) n),
      (x : (nerve (Join K (Fin (r + 1)))) _⦋n⦌) ∈ T.obj (op ⦋n⦌) →
        (∀ i, joinClass P r (x.obj i)) →
          (x : (nerve (Join K (Fin (r + 1)))) _⦋n⦌) ∈ U.obj (op ⦋n⦌)) :
    IsReflectClosed (hasReflections_joinClass hP r) (A ⊔ U) T where
  le := sup_le hAT hUT
  mem_of_forall x hx h := Or.inr (hU' x hx h)
  mem_of_last {n} x _ hl := Or.inl (hA.mem_of_left x fun i ↦ by
    rcases hi : x.obj i with k | l
    · exact ⟨k, rfl⟩
    · have m := x.map (homOfLE (Fin.le_last i))
      rcases hn : x.obj (Fin.last n) with k | l'
      · rw [hi, hn] at m; exact (Join.false_of_right_to_left m).elim
      · exact absurd (hn ▸ trivial) hl)
  mem_ambient_of_face y b := fun ⟨hl, e⟩ ↦ by
    obtain ⟨k, hk⟩ := exists_left_of_isReflection hP hl.1
      ((hasReflections_joinClass hP r).isReflection _ hl.1)
    exact hT.mem_of_face y b.succ k ((congrArg Comma.right e).trans hk)
  mem_of_face y b := fun ⟨hl, e⟩ hy ↦ by
    obtain ⟨k, hk⟩ := exists_left_of_isReflection hP hl.1
      ((hasReflections_joinClass hP r).isReflection _ hl.1)
    rcases hy with hy | hy
    · exact Or.inl (hA.mem_of_face y b.succ k ((congrArg Comma.right e).trans hk) hy)
    · refine absurd ?_ hl.1
      have := hU _ hy b
      change joinClass P r (y.obj (b.succ.succAbove b)) at this
      rwa [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at this

variable {X S : SSet.{max u v}}

/-- Maps on two simplicial subsets that agree on their intersection extend over an inner
fibration, if their union is closed under inserting reflections. -/
theorem exists_lift {E : Type u} [Category.{v} E] {Z : E → Prop} {hZ : HasReflections Z}
    {A T : (nerve E).Subcomplex} {B : SSet.{max u v}} (φ : B ⟶ nerve E)
    (hR : IsReflectClosed hZ (A ⊔ Subcomplex.range φ) T)
    (hφ : ∀ d, Function.Injective (φ.app d))
    (f : (A : SSet.{max u v}) ⟶ X) (g : B ⟶ X) (q : X ⟶ S) [InnerFibration q]
    (w : (T : SSet.{max u v}) ⟶ S)
    (hf : f ≫ q = Subcomplex.homOfLE (le_sup_left.trans hR.le) ≫ w)
    (hg : g ≫ q = Subcomplex.lift φ (le_sup_right.trans hR.le) ≫ w)
    (hagree : ∀ d (x : B.obj d) (hx : φ.app d x ∈ A.obj d), g.app d x = f.app d ⟨_, hx⟩) :
    ∃ G : (T : SSet.{max u v}) ⟶ X, G ≫ q = w ∧
      Subcomplex.homOfLE (le_sup_left.trans hR.le) ≫ G = f ∧
        Subcomplex.lift φ (le_sup_right.trans hR.le) ≫ G = g := by
  let φ' : B ⟶ (T : SSet.{max u v}) := Subcomplex.lift φ (le_sup_right.trans hR.le)
  let A' : (T : SSet.{max u v}).Subcomplex := A.preimage T.ι
  obtain ⟨F, hFA, hFB, hFq⟩ := exists_glue_family A' (fun _ : PUnit.{1} ↦ φ')
    (Subcomplex.lift (A'.ι ≫ T.ι) (by rintro d _ ⟨x, rfl⟩; exact x.2) ≫ f) (fun _ ↦ g) q w
    (by rw [Category.assoc, hf]; rfl) (fun _ ↦ hg) (fun _ ↦ hagree)
    (fun _ _ d x x' _ h ↦ by rw [hφ d (congrArg Subtype.val h)])
  have hle : base (A ⊔ Subcomplex.range φ) T ≤ A' ⊔ ⨆ _ : PUnit.{1}, Subcomplex.range φ' := by
    rintro d x (hx | ⟨b, hb⟩)
    · exact Or.inl hx
    · refine Or.inr ?_
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨⟨⟩, b, Subtype.ext hb⟩
  have := (innerAnodyneExtensions_base hR) q (mem_innerFibrations q)
  have sq : CommSq (Subcomplex.homOfLE hle ≫ F) (base (A ⊔ Subcomplex.range φ) T).ι q w :=
    ⟨(congrArg (Subcomplex.homOfLE hle ≫ ·) hFq).trans rfl⟩
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · ext d x
    exact (congrArg (fun ψ ↦ ψ.app d ⟨⟨x.1, hR.le d (Or.inl x.2)⟩, Or.inl x.2⟩) sq.fac_left).trans
      (congrArg (fun ψ ↦ ψ.app d ⟨⟨x.1, hR.le d (Or.inl x.2)⟩, x.2⟩) hFA)
  · ext d x
    exact (congrArg (fun ψ ↦ ψ.app d ⟨φ'.app d x, Or.inr ⟨x, rfl⟩⟩) sq.fac_left).trans
      (congrArg (fun ψ ↦ ψ.app d x) (hFB ⟨⟩))

variable (hP : HasReflections P) {p : X ⟶ S} [InnerFibration p] {F : nerve (Join K (Fin 1)) ⟶ X}

include hP

/-- A cone is a colimit cone if its restriction to the reflective subcategory is one. -/
theorem isColimitOver_of_restrict (h : IsColimitOver p (nerveMap (inclFull P 0) ≫ F)) :
    IsColimitOver p F := by
  intro r f w hw hF
  let φ := nerveMap (inclFull P (r + 1))
  let f₁ : (rim P.FullSubcategory (r + 1) : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift ((rim P.FullSubcategory (r + 1)).ι ≫ φ)
      (by rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩; exact (inclFull_mem_rim_iff x.1).2 x.2) ≫ f
  obtain ⟨G₁, hG₁, hG₁w⟩ := h r f₁ (φ ≫ w) (by
      ext d x
      exact congrArg (fun ψ : (rim K (r + 1) : SSet.{max u v}) ⟶ S ↦ ψ.app d ⟨_, _⟩) hw) (by
      rw [← hF]
      ext d x
      refine congrArg (f.app d) (Subtype.ext ?_)
      exact congrArg (fun Φ : Join P.FullSubcategory (Fin 1) ⥤ Join K (Fin (r + 2)) ↦
        (nerveMap Φ).app d x) inclZero_comp_inclFull)
  obtain ⟨G, hGw, hGA, -⟩ := exists_lift (T := ⊤) φ (isReflectClosed_sup hP isLeftClosed_rim
      isLeftClosed_top le_top le_top (fun x ⟨x', hx'⟩ i ↦ hx' ▸ joinClass_inclFull_obj _)
      fun x _ hx ↦ exists_comp_inclFull_eq x hx)
    (nerveMap_app_injective _ inclFull_obj_injective) f G₁ p ((⊤ : Subcomplex _).ι ≫ w)
    hw hG₁w
    (fun ⟨⟨d⟩⟩ x hx ↦
      (congrArg (fun ψ ↦ ψ.app _ ⟨x, (inclFull_mem_rim_iff x).1 hx⟩) hG₁).trans rfl)
  exact ⟨Subcomplex.lift (𝟙 _) le_top ≫ G, hGA, by rw [Category.assoc, hGw]; rfl⟩

/-- The restriction of a colimit cone to the reflective subcategory is a colimit cone. -/
theorem isColimitOver_restrict [Quasicategory S] (h : IsColimitOver p F) :
    IsColimitOver p (nerveMap (inclFull P 0) ≫ F) := by
  intro r f w hw hf
  let φ := nerveMap (inclFull P (r + 1))
  let ψ : (rim P.FullSubcategory (r + 1) : SSet.{max u v}) ⟶ nerve (Join K (Fin (r + 2))) :=
    (rim P.FullSubcategory (r + 1)).ι ≫ φ
  let A := Subcomplex.range (nerveMap (inclZero K (r + 1)))
  have hA : ∀ {d : ℕ} (x : ComposableArrows (Join P.FullSubcategory (Fin (r + 2))) d),
      φ.app (op ⦋d⦌) x ∈ A.obj (op ⦋d⦌) →
        ∃ y : ComposableArrows (Join P.FullSubcategory (Fin 1)) d,
          y ⋙ inclZero P.FullSubcategory (r + 1) = x := by
    intro d x hx
    refine (mem_range_inclZero x).2 fun i l hl ↦ (mem_range_inclZero _).1 hx i l ?_
    exact congrArg (inclFull P (r + 1)).obj hl
  have hcomm : ∀ {d : SimplexCategoryᵒᵖ} (y : (nerve (Join P.FullSubcategory (Fin 1))).obj d),
      φ.app d ((nerveMap (inclZero P.FullSubcategory (r + 1))).app d y) =
        (nerveMap (inclZero K (r + 1))).app d ((nerveMap (inclFull P 0)).app d y) := fun {d} y ↦
    congrArg (fun Φ : Join P.FullSubcategory (Fin 1) ⥤ Join K (Fin (r + 2)) ↦
      (nerveMap Φ).app d y) inclZero_comp_inclFull
  have hinj : ∀ d, Function.Injective ((nerveMap (inclZero K (r + 1))).app d) := fun d x y h ↦ by
    refine comp_injective_of_faithful (inclZero K (r + 1)) ?_ h
    exact mapPair_obj_injective _ _ (fun _ _ e ↦ e) fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) _ _
  have : Mono (nerveMap (inclZero K (r + 1))) :=
    have := fun d ↦ (mono_iff_injective _).2 (hinj d)
    NatTrans.mono_of_mono_app _
  let g : (A : SSet.{max u v}) ⟶ X := inv (Subcomplex.toRange _) ≫ F
  have hg : ∀ d (y : (nerve (Join K (Fin 1))).obj d),
      g.app d ((Subcomplex.toRange (nerveMap (inclZero K (r + 1)))).app d y) = F.app d y :=
    fun d y ↦ congrArg (fun e : nerve (Join K (Fin 1)) ⟶ X ↦ e.app d y)
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange (nerveMap (inclZero K (r + 1)))) F)
  have hfF : ∀ d (y : (nerve (Join P.FullSubcategory (Fin 1))).obj d),
      f.app d ⟨_, nerveMap_inclZero_mem_rim r y⟩ = F.app d ((nerveMap (inclFull P 0)).app d y) :=
    fun d y ↦ congrArg (fun e ↦ e.app d y) hf
  -- extend the image in the base
  obtain ⟨W, -, hWA, hWB⟩ := exists_lift (T := ⊤) (A := A) φ (isReflectClosed_sup hP
      isLeftClosed_range_inclZero isLeftClosed_top le_top le_top
      (fun x ⟨x', hx'⟩ i ↦ hx' ▸ joinClass_inclFull_obj _)
      fun x _ hx ↦ exists_comp_inclFull_eq x hx)
    (nerveMap_app_injective _ inclFull_obj_injective) (g ≫ p) w (Limits.terminal.from S)
    (Limits.terminal.from _) (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
    (fun ⟨⟨d⟩⟩ x hx ↦ by
      obtain ⟨y, rfl⟩ := hA x hx
      have key : ∀ z (hz : z ∈ A.obj _), z = φ.app _ ((nerveMap (inclZero _ (r + 1))).app _ y) →
          g.app _ ⟨z, hz⟩ = F.app _ ((nerveMap (inclFull P 0)).app _ y) := fun z hz e ↦ by
        rw [← hg]
        exact congrArg (g.app _) (Subtype.ext (e.trans (hcomm y)))
      refine Eq.trans ?_ (congrArg (p.app _) (key _ hx rfl)).symm
      exact (congrArg (fun e ↦ e.app _ ⟨_, nerveMap_inclZero_mem_rim r y⟩) hw).symm.trans
        (congrArg (p.app _) (hfF _ y)))
  let W' : nerve (Join K (Fin (r + 2))) ⟶ S := Subcomplex.lift (𝟙 _) le_top ≫ W
  -- extend the map on the rim
  have hψ : Subcomplex.range ψ ≤ rim K (r + 1) := by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    exact (inclFull_mem_rim_iff x.1).2 x.2
  have hAT : A ≤ rim K (r + 1) := by
    rintro d _ ⟨x, rfl⟩
    exact nerveMap_inclZero_mem_rim r x
  obtain ⟨f₂, hf₂w, hf₂A, hf₂B⟩ := exists_lift (A := A) ψ (isReflectClosed_sup hP
      isLeftClosed_range_inclZero isLeftClosed_rim hAT hψ
      (fun x ⟨x', hx'⟩ i ↦ hx' ▸ joinClass_inclFull_obj _)
      fun x hxT hx ↦ by
        obtain ⟨x', rfl⟩ := exists_comp_inclFull_eq x hx
        exact ⟨⟨x', (inclFull_mem_rim_iff x').1 hxT⟩, rfl⟩)
    (fun d x y e ↦ Subtype.ext (nerveMap_app_injective _ inclFull_obj_injective d e)) g f p
    ((rim K (r + 1)).ι ≫ W')
    hWA.symm (hw.trans (congrArg ((rim P.FullSubcategory (r + 1)).ι ≫ ·) hWB.symm))
    (fun ⟨⟨d⟩⟩ ⟨x, hxr⟩ hx ↦ by
      obtain ⟨y, rfl⟩ := hA x hx
      exact (hfF _ y).trans ((hg _ _).symm.trans (congrArg (g.app _) (Subtype.ext (hcomm y).symm))))
  obtain ⟨G, hG, hGW⟩ := h r f₂ W' hf₂w (by
    ext d y
    refine Eq.trans ?_ (hg d y)
    exact congrArg (fun e ↦ e.app d ⟨_, y, rfl⟩) hf₂A)
  refine ⟨φ ≫ G, ?_, ?_⟩
  · rw [← hf₂B, ← hG]; rfl
  · rw [Category.assoc, hGW]; exact hWB

/-- **A cone is a colimit cone exactly when its restriction to a reflective full subcategory
is one.** -/
theorem isColimitOver_iff [Quasicategory S] :
    IsColimitOver p F ↔ IsColimitOver p (nerveMap (inclFull P 0) ≫ F) :=
  ⟨isColimitOver_restrict hP, isColimitOver_of_restrict hP⟩

/-- **A colimit cone on a reflective full subcategory extends** to a colimit cone over any given
image in the base and any given diagram. -/
theorem exists_isColimitOver_extension (G₁ : nerve (Join P.FullSubcategory (Fin 1)) ⟶ X)
    (D : nerve K ⟶ X) (w : nerve (Join K (Fin 1)) ⟶ S)
    (hG₁ : G₁ ≫ p = nerveMap (inclFull P 0) ≫ w)
    (hD : D ≫ p = nerveMap (Join.inclLeft K (Fin 1)) ≫ w)
    (hagree : nerveMap P.ι ≫ D = nerveMap (Join.inclLeft P.FullSubcategory (Fin 1)) ≫ G₁)
    (hcol : IsColimitOver p G₁) :
    ∃ G : nerve (Join K (Fin 1)) ⟶ X, nerveMap (inclFull P 0) ≫ G = G₁ ∧
      nerveMap (Join.inclLeft K (Fin 1)) ≫ G = D ∧ G ≫ p = w ∧ IsColimitOver p G := by
  let ι₀ := nerveMap (Join.inclLeft K (Fin 1))
  let A := Subcomplex.range ι₀
  have hinj : ∀ d, Function.Injective (ι₀.app d) :=
    nerveMap_app_injective _ fun _ _ e ↦ by injection e
  have : Mono ι₀ :=
    have := fun d ↦ (mono_iff_injective _).2 (hinj d)
    NatTrans.mono_of_mono_app _
  let g : (A : SSet.{max u v}) ⟶ X := inv (Subcomplex.toRange ι₀) ≫ D
  have hg : ∀ d (y : (nerve K).obj d), g.app d ((Subcomplex.toRange ι₀).app d y) = D.app d y :=
    fun d y ↦ congrArg (fun e : nerve K ⟶ X ↦ e.app d y)
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange ι₀) D)
  obtain ⟨G, hGw, hGA, hGB⟩ := exists_lift (T := ⊤) (A := A) (nerveMap (inclFull P 0))
    (isReflectClosed_sup hP isLeftClosed_range_inclLeft isLeftClosed_top le_top le_top
      (fun x ⟨x', hx'⟩ i ↦ hx' ▸ joinClass_inclFull_obj _)
      fun x _ hx ↦ exists_comp_inclFull_eq x hx)
    (nerveMap_app_injective _ inclFull_obj_injective) g G₁ p ((⊤ : Subcomplex _).ι ≫ w)
    (by rw [Category.assoc, hD]; exact (congrArg (inv (Subcomplex.toRange ι₀) ≫ ·)
      (Category.assoc (Subcomplex.toRange ι₀) A.ι w)).trans (IsIso.inv_hom_id_assoc _ _))
    hG₁
    (fun d x ⟨y, hy⟩ ↦ by
      obtain ⟨x', hx'⟩ := exists_comp_eq (Join.inclLeft P.FullSubcategory (Fin 1))
        (x : ComposableArrows (Join P.FullSubcategory (Fin 1)) d.unop.len) fun i ↦ by
          have hi := Functor.congr_obj hy i
          rcases hxi : (x : ComposableArrows _ d.unop.len).obj i with a | l
          · exact ⟨a, rfl⟩
          · replace hi : Join.left ((y : ComposableArrows K d.unop.len).obj i) =
                (inclFull P 0).obj ((x : ComposableArrows _ d.unop.len).obj i) := hi
            rw [hxi] at hi
            cases hi
      obtain rfl : x = x' ⋙ Join.inclLeft _ _ := hx'.symm
      refine ((congrArg (fun e ↦ e.app d x') hagree).symm.trans ?_).trans
        (congrArg (g.app d) (Subtype.ext rfl))
      exact (hg d (x' ⋙ P.ι)).symm)
  refine ⟨Subcomplex.lift (𝟙 _) le_top ≫ G, ?_, ?_, by rw [Category.assoc, hGw]; rfl, ?_⟩
  · rw [← hGB]; rfl
  · ext d y
    exact (congrArg (fun e ↦ e.app d ((Subcomplex.toRange ι₀).app d y)) hGA).trans (hg d y)
  · refine isColimitOver_of_restrict hP ?_
    rwa [show nerveMap (inclFull P 0) ≫ Subcomplex.lift (𝟙 _) le_top ≫ G = G₁ from
      hGB ▸ rfl]

end InfinityCat.Reflective
