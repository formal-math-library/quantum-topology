import Canon.LanglandsSatake.CodimensionClasses
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction

/-!
# Products of families of classes

The product of two families of classes of all degrees is associative, has the maps of degree zero
as units, and is carried to the product of the images by exact functors. Images of families are
natural in the functor, and for an exact bifunctor families in the two variables commute when one
of them lives in even degrees.

## Main results

* `LanglandsSatake.gradedComp_assoc`, `LanglandsSatake.gradedMap_gradedComp`,
  `LanglandsSatake.gradedMap_square`, `LanglandsSatake.gradedMap_interchange`.
-/

noncomputable section

universe w w' w₁ w₂ v v' v₁ v₂ u u' u₁ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Finset

namespace LanglandsSatake

section Algebra

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A B D E : C}

/-- A map as a family of classes. -/
def gradedOf (g : A ⟶ B) : ∀ n, Ext A B n
  | 0 => Ext.mk₀ g
  | _ + 1 => 0

theorem comp_finset_sum {ι : Type*} (s : Finset ι) {p q n : ℕ} (a : Ext A B p)
    (f : ι → Ext B D q) (h : p + q = n) :
    a.comp (∑ i ∈ s, f i) h = ∑ i ∈ s, a.comp (f i) h :=
  map_sum (AddMonoidHom.mk' (fun b : Ext B D q => a.comp b h) fun b b' => Ext.comp_add a b b' h) f s

theorem finset_sum_comp {ι : Type*} (s : Finset ι) {p q n : ℕ} (f : ι → Ext A B p)
    (b : Ext B D q) (h : p + q = n) :
    (∑ i ∈ s, f i).comp b h = ∑ i ∈ s, (f i).comp b h :=
  map_sum (AddMonoidHom.mk' (fun a : Ext A B p => a.comp b h) fun a a' => Ext.add_comp a a' b h) f s

/-- The composite in a given degree, zero when the degrees do not add up to it. -/
def compIn (n : ℕ) {i j : ℕ} (a : Ext A B i) (b : Ext B D j) : Ext A D n :=
  if h : i + j = n then a.comp b h else 0

theorem gradedComp_eq (x : ∀ i, Ext A B i) (y : ∀ j, Ext B D j) (n : ℕ) :
    gradedComp x y n = ∑ p ∈ antidiagonal n, compIn n (x p.1) (y p.2) := by
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun p _ => by rw [compIn, dif_pos (mem_antidiagonal.1 p.2)]

theorem compIn_assoc {n i j l m m' : ℕ} (a : Ext A B i) (b : Ext B D j) (c : Ext D E l)
    (hm : i + j = m) (hm' : j + l = m') (hn : i + j + l = n) :
    compIn n (compIn m a b) c = compIn n a (compIn m' b c) := by
  simp only [compIn, dif_pos hm, dif_pos hm', dif_pos (show m + l = n by omega),
    dif_pos (show i + m' = n by omega)]
  exact Ext.comp_assoc a b c _ _ hn

/-- **The product of families is associative.** -/
theorem gradedComp_assoc (x : ∀ i, Ext A B i) (y : ∀ j, Ext B D j) (z : ∀ l, Ext D E l) :
    gradedComp (gradedComp x y) z = gradedComp x (gradedComp y z) := by
  funext n
  simp only [gradedComp_eq]
  have h₁ : ∀ p ∈ antidiagonal n,
      compIn n (∑ q ∈ antidiagonal p.1, compIn p.1 (x q.1) (y q.2)) (z p.2) =
        ∑ q ∈ antidiagonal p.1, compIn n (compIn p.1 (x q.1) (y q.2)) (z p.2) := fun p hp => by
    simp only [compIn, dif_pos (mem_antidiagonal.1 hp), finset_sum_comp]
  have h₂ : ∀ p ∈ antidiagonal n,
      compIn n (x p.1) (∑ q ∈ antidiagonal p.2, compIn p.2 (y q.1) (z q.2)) =
        ∑ q ∈ antidiagonal p.2, compIn n (x p.1) (compIn p.2 (y q.1) (z q.2)) := fun p hp => by
    simp only [compIn, dif_pos (mem_antidiagonal.1 hp), comp_finset_sum]
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨(p.2.1, p.2.2 + p.1.2), (p.2.2, p.1.2)⟩)
    (fun p => ⟨(p.1.1 + p.2.1, p.2.2), (p.1.1, p.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨m, l⟩, ⟨i, j⟩⟩ hp
    simp only [mem_sigma, mem_antidiagonal, and_true] at hp ⊢
    omega
  · rintro ⟨⟨i, m⟩, ⟨j, l⟩⟩ hp
    simp only [mem_sigma, mem_antidiagonal, and_true] at hp ⊢
    omega
  · rintro ⟨⟨m, l⟩, ⟨i, j⟩⟩ hp
    simp only [mem_sigma, mem_antidiagonal] at hp
    obtain ⟨-, rfl⟩ := hp
    rfl
  · rintro ⟨⟨i, m⟩, ⟨j, l⟩⟩ hp
    simp only [mem_sigma, mem_antidiagonal] at hp
    obtain ⟨-, rfl⟩ := hp
    rfl
  · rintro ⟨⟨m, l⟩, ⟨i, j⟩⟩ hp
    simp only [mem_sigma, mem_antidiagonal] at hp
    exact compIn_assoc (x i) (y j) (z l) hp.2 rfl (by omega)

theorem gradedOf_gradedComp (g : A ⟶ B) (y : ∀ j, Ext B D j) :
    gradedComp (gradedOf g) y = gradedPre g y := by
  funext n
  rw [gradedComp_eq, Finset.sum_eq_single (0, n)]
  · simp [compIn, gradedOf, gradedPre]
  · rintro ⟨i, j⟩ hp hne
    match i with
    | 0 =>
      obtain rfl : j = n := by simpa using hp
      exact absurd rfl hne
    | i + 1 => simp [compIn, gradedOf]
  · simp

theorem gradedComp_gradedOf (x : ∀ i, Ext A B i) (g : B ⟶ D) :
    gradedComp x (gradedOf g) = gradedPost x g := by
  funext n
  rw [gradedComp_eq, Finset.sum_eq_single (n, 0)]
  · simp [compIn, gradedOf, gradedPost]
  · rintro ⟨i, j⟩ hp hne
    match j with
    | 0 =>
      obtain rfl : i = n := by simpa using hp
      exact absurd rfl hne
    | j + 1 => simp [compIn, gradedOf]
  · simp

theorem gradedPre_gradedComp (g : A ⟶ B) (x : ∀ i, Ext B D i) (y : ∀ j, Ext D E j) :
    gradedComp (gradedPre g x) y = gradedPre g (gradedComp x y) := by
  rw [← gradedOf_gradedComp, gradedComp_assoc, gradedOf_gradedComp]

theorem gradedComp_gradedPost (x : ∀ i, Ext A B i) (y : ∀ j, Ext B D j) (g : D ⟶ E) :
    gradedComp x (gradedPost y g) = gradedPost (gradedComp x y) g := by
  rw [← gradedComp_gradedOf, ← gradedComp_assoc, gradedComp_gradedOf]

theorem gradedPost_gradedComp (x : ∀ i, Ext A B i) (g : B ⟶ D) (y : ∀ j, Ext D E j) :
    gradedComp (gradedPost x g) y = gradedComp x (gradedPre g y) := by
  rw [← gradedComp_gradedOf, gradedComp_assoc, gradedOf_gradedComp]

theorem gradedPre_gradedPre (f : A ⟶ B) (g : B ⟶ D) (y : ∀ j, Ext D E j) :
    gradedPre f (gradedPre g y) = gradedPre (f ≫ g) y :=
  funext fun n => Ext.mk₀_comp_mk₀_assoc f g (y n)

theorem gradedPre_gradedPost (f : A ⟶ B) (y : ∀ j, Ext B D j) (g : D ⟶ E) :
    gradedPost (gradedPre f y) g = gradedPre f (gradedPost y g) := by
  rw [← gradedOf_gradedComp, ← gradedComp_gradedPost, gradedOf_gradedComp]

theorem gradedPost_gradedPost (x : ∀ i, Ext A B i) (g : B ⟶ D) (h : D ⟶ E) :
    gradedPost (gradedPost x g) h = gradedPost x (g ≫ h) :=
  funext fun n => by simp [gradedPost]

theorem gradedPre_id (y : ∀ j, Ext A B j) : gradedPre (𝟙 A) y = y :=
  funext fun _ => Ext.mk₀_id_comp _

theorem gradedPost_id (x : ∀ i, Ext A B i) : gradedPost x (𝟙 B) = x :=
  funext fun _ => Ext.comp_mk₀_id _

theorem gradedPre_gradedOf (f : A ⟶ B) (g : B ⟶ D) :
    gradedPre f (gradedOf g) = gradedOf (f ≫ g) := by
  funext n
  match n with
  | 0 => exact Ext.mk₀_comp_mk₀ f g
  | n + 1 => simp [gradedPre, gradedOf]

/-- A family supported in even degrees. -/
def IsEven (x : ∀ i, Ext A B i) : Prop :=
  ∀ n, Odd n → x n = 0

theorem isEven_gradedOf (g : A ⟶ B) : IsEven (gradedOf g)
  | 0, h => absurd h (by simp)
  | _ + 1, _ => rfl

theorem IsEven.gradedComp {x : ∀ i, Ext A B i} {y : ∀ j, Ext B D j} (hx : IsEven x)
    (hy : IsEven y) : IsEven (LanglandsSatake.gradedComp x y) := fun n hn => by
  rw [gradedComp_eq]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [compIn, dif_pos (mem_antidiagonal.1 hp)]
  rcases Nat.even_or_odd p.1 with h₁ | h₁
  · have h₂ : Odd p.2 := by
      rw [← mem_antidiagonal.1 hp, Nat.odd_add] at hn
      exact Nat.not_even_iff_odd.1 fun h => (Nat.not_odd_iff_even.2 h₁) (hn.2 h)
    rw [hy p.2 h₂]
    exact Ext.comp_zero _ _ _ _ _
  · rw [hx _ h₁, Ext.zero_comp]

theorem IsEven.gradedPre (g : A ⟶ B) {y : ∀ j, Ext B D j} (hy : IsEven y) :
    IsEven (LanglandsSatake.gradedPre g y) := fun n hn => by
  simp [LanglandsSatake.gradedPre, hy n hn]

theorem IsEven.gradedPost {x : ∀ i, Ext A B i} (hx : IsEven x) (g : B ⟶ D) :
    IsEven (LanglandsSatake.gradedPost x g) := fun n hn => by
  simp [LanglandsSatake.gradedPost, hx n hn]

end Algebra

section Functors

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A B E : C}

/-- **Exact functors carry products of families to products.** -/
theorem gradedMap_gradedComp (x : ∀ i, Ext A B i) (y : ∀ j, Ext B E j) :
    gradedMap F (gradedComp x y) = gradedComp (gradedMap F x) (gradedMap F y) := by
  funext n
  refine (map_sum (F.mapExtAddHom A E n) _ _).trans (Finset.sum_congr rfl fun p _ => ?_)
  exact Ext.mapExactFunctor_comp _ _ _ _

theorem gradedMap_gradedOf (g : A ⟶ B) :
    gradedMap F (gradedOf g) = gradedOf (F.map g) := by
  funext n
  match n with
  | 0 => exact Ext.mapExactFunctor_mk₀ F g
  | n + 1 => exact Ext.mapExactFunctor_zero F _ _ _

theorem gradedMap_gradedPre (g : A ⟶ B) (y : ∀ j, Ext B E j) :
    gradedMap F (gradedPre g y) = gradedPre (F.map g) (gradedMap F y) := by
  rw [← gradedOf_gradedComp, gradedMap_gradedComp, gradedMap_gradedOf, gradedOf_gradedComp]

theorem gradedMap_gradedPost (x : ∀ i, Ext A B i) (g : B ⟶ E) :
    gradedMap F (gradedPost x g) = gradedPost (gradedMap F x) (F.map g) := by
  rw [← gradedComp_gradedOf, gradedMap_gradedComp, gradedMap_gradedOf, gradedComp_gradedOf]

theorem IsEven.gradedMap {x : ∀ i, Ext A B i} (hx : IsEven x) :
    IsEven (LanglandsSatake.gradedMap F x) := fun n hn => by
  simp [LanglandsSatake.gradedMap, hx n hn]

variable [EnoughInjectives C] {F} {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

omit [HasExt.{w'} D] in
/-- The identity functor induces the identity on classes, the source having enough injectives. -/
theorem mapExactFunctor_id_of_enoughInjectives {n : ℕ} (a : Ext A B n) :
    a.mapExactFunctor (𝟭 C) = a := by
  induction n generalizing B with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A B).2 a
    simp [Ext.mapExactFunctor_mk₀]
  | succ n ih =>
    obtain ⟨b, rfl⟩ := ExtExternal.exists_comp_extClass a
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih]
    rfl

omit [HasExt.{w'} D] in
/-- The identity functor carries a family to itself. -/
theorem gradedMap_id (x : ∀ i, Ext A B i) : gradedMap (𝟭 C) x = x :=
  funext fun n => mapExactFunctor_id_of_enoughInjectives (x n)

/-- A transformation of exact functors commutes with the images of families. -/
theorem gradedMap_naturality (η : F ⟶ G) (x : ∀ i, Ext A B i) :
    gradedPost (gradedMap F x) (η.app B) = gradedPre (η.app A) (gradedMap G x) :=
  funext fun n => ExtExternal.mapExactFunctor_naturality η (x n)

end Functors

section Square

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁] [HasExt.{w₁} D₁]
  {E : Type u₂} [Category.{v₂} E] [Abelian E] [HasExt.{w₂} E]
  {D₂ : Type u'} [Category.{v'} D₂] [Abelian D₂] [HasExt.{w'} D₂]
  (F : C ⥤ D₁) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (F' : D₁ ⥤ E) [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (G : C ⥤ D₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (G' : D₂ ⥤ E) [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

/-- Families along a square of exact functors. -/
theorem gradedMap_square (τ : F ⋙ F' ⟶ G ⋙ G') {A B : C} (x : ∀ i, Ext A B i) :
    gradedPost (gradedMap F' (gradedMap F x)) (τ.app B) =
      gradedPre (τ.app A) (gradedMap G' (gradedMap G x)) :=
  funext fun n => ExtAction.mapExactFunctor_square F F' G G' τ (x n)

/-- Families along a transformation from a composite of exact functors to one of them. -/
theorem gradedMap_triangle {H : C ⥤ E} [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] (τ : H ⟶ F ⋙ F') {A B : C} (x : ∀ i, Ext A B i) :
    gradedPost (gradedMap H x) (τ.app B) =
      gradedPre (τ.app A) (gradedMap F' (gradedMap F x)) := by
  funext n
  have := comp_preservesFiniteLimits F F'
  have := comp_preservesFiniteColimits F F'
  rw [gradedPre, gradedMap, gradedMap,
    ← ExtAction.mapExactFunctor_comp_functor F F' (x n)]
  exact ExtExternal.mapExactFunctor_naturality τ (x n)

end Square

section Threefold

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁] [HasExt.{w₁} D₁] [EnoughInjectives D₁]
  {D₂ : Type u₂} [Category.{v₂} D₂] [Abelian D₂] [HasExt.{w₂} D₂]
  {E : Type u'} [Category.{v'} E] [Abelian E] [HasExt.{w'} E]
  (F : C ⥤ D₁) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (F' : D₁ ⥤ D₂) [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (F'' : D₂ ⥤ E) [F''.Additive] [PreservesFiniteLimits F''] [PreservesFiniteColimits F'']

omit [EnoughInjectives D₁] [HasExt.{w'} E] in
/-- The image under a composite of exact functors is the composite of the images. -/
theorem gradedMap_comp [(F ⋙ F').Additive] [PreservesFiniteLimits (F ⋙ F')]
    [PreservesFiniteColimits (F ⋙ F')] {A B : C} (x : ∀ i, Ext A B i) :
    gradedMap (F ⋙ F') x = gradedMap F' (gradedMap F x) :=
  funext fun n => ExtAction.mapExactFunctor_comp_functor F F' (x n)

variable {D₃ : Type u'} [Category.{v'} D₃] [Abelian D₃] [HasExt.{w'} D₃]
  (G : C ⥤ D₃) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (G' : D₃ ⥤ E) [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

omit [EnoughInjectives D₁] in
/-- Families along a transformation from three exact functors to two. -/
theorem gradedMap_middle (τ : (F ⋙ F') ⋙ F'' ⟶ G ⋙ G') {A B : C} (x : ∀ i, Ext A B i) :
    gradedPost (gradedMap F'' (gradedMap F' (gradedMap F x))) (τ.app B) =
      gradedPre (τ.app A) (gradedMap G' (gradedMap G x)) := by
  have : (F ⋙ F').Additive := inferInstance
  have := comp_preservesFiniteLimits F F'
  have := comp_preservesFiniteColimits F F'
  rw [← gradedMap_comp F F']
  exact gradedMap_square (F ⋙ F') F'' G G' τ x

/-- Families along a transformation from three exact functors to one. -/
theorem gradedMap_triangle' {H : C ⥤ E} [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] (τ : F ⋙ (F' ⋙ F'') ⟶ H) {A B : C} (x : ∀ i, Ext A B i) :
    gradedPost (gradedMap F'' (gradedMap F' (gradedMap F x))) (τ.app B) =
      gradedPre (τ.app A) (gradedMap H x) := by
  have : (F' ⋙ F'').Additive := inferInstance
  have := comp_preservesFiniteLimits F' F''
  have := comp_preservesFiniteColimits F' F''
  have := comp_preservesFiniteLimits F (F' ⋙ F'')
  have := comp_preservesFiniteColimits F (F' ⋙ F'')
  rw [← gradedMap_comp F' F'', ← gradedMap_comp F (F' ⋙ F'')]
  exact gradedMap_naturality τ x

end Threefold

section Bifunctor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w₁} C₁] [EnoughInjectives C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasExt.{w₂} C₂] [EnoughInjectives C₂]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- **Families in the two variables commute when one of them is even.** -/
theorem gradedMap_interchange {X X' : C₁} {Y Y' : C₂} {x : ∀ i, Ext X X' i}
    {y : ∀ j, Ext Y Y' j} (he : IsEven x ∨ IsEven y) :
    gradedComp (gradedMap (B.flip.obj Y) x) (gradedMap (B.obj X') y) =
      gradedComp (gradedMap (B.obj X) y) (gradedMap (B.flip.obj Y') x) := by
  funext n
  rw [gradedComp_eq, gradedComp_eq]
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => by simpa [add_comm] using hp)
    (fun p hp => by simpa [add_comm] using hp) (fun _ _ => rfl) (fun _ _ => rfl) fun p hp => ?_
  rcases p with ⟨i, j⟩
  have hij : i + j = n := mem_antidiagonal.1 hp
  simp only [compIn, gradedMap, Prod.fst_swap, Prod.snd_swap, dif_pos hij,
    dif_pos ((add_comm j i).trans hij)]
  by_cases h : Even i ∨ Even j
  · exact ExtAction.interchange_of_even B hij h (x i) (y j)
  · simp only [not_or, Nat.not_even_iff_odd] at h
    rcases he with he | he
    · simp [he i h.1]
    · simp [he j h.2]

end Bifunctor

end LanglandsSatake
