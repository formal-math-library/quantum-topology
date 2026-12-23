import Canon.Lemmas.InfinityCat.KanExtension.BelowMap
import Canon.Lemmas.InfinityCat.KanExtension.ConeFamily
import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.Along

/-!
# Colimit cones of modules

A cone of modules over a commutative algebra is a family of values at the semi-inert maps out of
its pointed finite sets.  It is a colimit cone over pointed finite sets as soon as, at every
semi-inert map out of the apex, the values over this map form a colimit cone.  Indeed a map on a
rim is given at the null maps too; as these are reflective, it extends to the chains of null maps
below which objects of the index category are added, and from there by relative left Kan
extension (compare Lurie, *Higher algebra*, Proposition 3.4.4.6).

## Main definitions and results

* `InfinityCat.SemiInertAlong.rimPart`, `InfinityCat.SemiInertAlong.nullPart`,
  `InfinityCat.SemiInertAlong.lowPart`: parts of the nerve of semi-inert maps.
* `InfinityCat.commutativeModulesOver.isColimitOver_of_values`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace SemiInertAlong

variable {K : Type u} [Category.{0} K] {n : ℕ} (γ : Join K (Fin (n + 1)) ⥤ FinPtd.{u})

/-- The chains that miss a vertex. -/
def rimPart : (nerve (SemiInertAlong γ)).Subcomplex :=
  (NerveCone.rim K n).preimage (nerveMap (base γ))

/-- The chains of null maps. -/
def nullPart : (nerve (SemiInertAlong γ)).Subcomplex where
  obj d := {z | ∀ i, FinPtd.IsNull
    ((z : ComposableArrows (SemiInertAlong γ) d.unop.len).obj i).obj.hom}
  map _ _ h _ := h _

/-- The chains of maps that are null or start at an object of the index category. -/
def lowPart : (nerve (SemiInertAlong γ)).Subcomplex where
  obj d := {z | ∀ i, FinPtd.IsNull
      ((z : ComposableArrows (SemiInertAlong γ) d.unop.len).obj i).obj.hom ∨
    ∃ a, ((z : ComposableArrows (SemiInertAlong γ) d.unop.len).obj i).obj.left = Join.left a}
  map _ _ h _ := h _

variable {γ}

/-- An arrow to an object of the index category starts at one. -/
theorem exists_left_of_hom {x y : Join K (Fin (n + 1))} (f : x ⟶ y) {a : K}
    (hy : y = Join.left a) : ∃ b, x = Join.left b := by
  subst hy
  rcases x with b | l
  · exact ⟨b, rfl⟩
  · exact (Join.false_of_right_to_left f).elim

/-- An arrow out of a vertex ends at a later one. -/
theorem exists_right_of_hom {x y : Join K (Fin (n + 1))} (f : x ⟶ y) {l : Fin (n + 1)}
    (hx : x = Join.right l) : ∃ l', l ≤ l' ∧ y = Join.right l' := by
  subst hx
  rcases y with b | l'
  · exact (Join.false_of_right_to_left f).elim
  · exact ⟨l', leOfHom f.down, rfl⟩

/-- A reflection among the null maps keeps the vertex. -/
theorem left_eq_right_of_isReflection {a z : SemiInertAlong γ} {f : a ⟶ z}
    (hf : Reflective.IsReflection (fun b : SemiInertAlong γ ↦ FinPtd.IsNull b.obj.hom) f)
    {l : Fin (n + 1)} (h : z.obj.left = Join.right l) : a.obj.left = Join.right l := by
  obtain ⟨s, -⟩ := hf.existsUnique (z' := forgetImage a) (fun _ ↦ rfl) (toForgetImage a)
  obtain ⟨l', hl, h'⟩ := exists_right_of_hom s.hom.left h
  obtain ⟨l'', hl', h''⟩ := exists_right_of_hom f.hom.left h'
  obtain rfl : l'' = l := Join.right.inj (h''.symm.trans h)
  exact h'.trans (congrArg Join.right (le_antisymm hl' hl))

variable (γ)

/-- The null maps are reflective. -/
theorem hasReflections_isNull :
    Reflective.HasReflections (fun b : SemiInertAlong γ ↦ FinPtd.IsNull b.obj.hom) :=
  fun a _ ↦ ⟨_, _, isReflection_toForgetImage a⟩

/-- The values on a rim and on null maps determine those on low chains. -/
theorem isReflectClosed :
    Reflective.IsReflectClosed (hasReflections_isNull γ) (rimPart γ ⊔ nullPart γ)
      (rimPart γ ⊔ lowPart γ) := by
  have hcases : ∀ {m : ℕ} (y : ComposableArrows (SemiInertAlong γ) (m + 1)) (b : Fin (m + 1)),
      Reflective.IsReflected (hasReflections_isNull γ) y b → ∀ i, ∃ j,
        (∀ l, (y.obj i).obj.left = Join.right l →
          (y.obj (b.succ.succAbove j)).obj.left = Join.right l) ∧
        (FinPtd.IsNull (y.obj (b.succ.succAbove j)).obj.hom → FinPtd.IsNull (y.obj i).obj.hom) ∧
        ((∃ a, (y.obj (b.succ.succAbove j)).obj.left = Join.left a) →
          FinPtd.IsNull (y.obj i).obj.hom ∨ ∃ a, (y.obj i).obj.left = Join.left a) := by
    intro m y b ⟨hb, h⟩ i
    by_cases hi : i = b.succ
    · subst hi
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := b.castSucc) (y := b.succ)
        Fin.castSucc_lt_succ.ne
      have e : y.obj b.succ = _ := congrArg Comma.right h
      have hr := (hasReflections_isNull γ).isReflection _ hb.1
      have hnull : FinPtd.IsNull (y.obj b.succ).obj.hom := by
        rw [e]
        exact hr.mem
      refine ⟨j, fun l hl ↦ ?_, fun _ ↦ hnull, fun _ ↦ Or.inl hnull⟩
      rw [hj]
      exact left_eq_right_of_isReflection hr
        ((congrArg (fun z : SemiInertAlong γ ↦ z.obj.left) e).symm.trans hl)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, fun _ ↦ id, id, Or.inr⟩
  have hrim : ∀ {m : ℕ} (y : ComposableArrows (SemiInertAlong γ) (m + 1)) (b : Fin (m + 1)),
      Reflective.IsReflected (hasReflections_isNull γ) y b →
      (nerve _).δ b.succ y ∈ (rimPart γ).obj (op ⦋m⦌) →
        (y : (nerve (SemiInertAlong γ)) _⦋m + 1⦌) ∈ (rimPart γ).obj (op ⦋m + 1⦌) := by
    rintro m y b hy ⟨l, hl⟩
    refine ⟨l, fun i hi ↦ ?_⟩
    obtain ⟨j, h₁, -⟩ := hcases y b hy i
    exact hl j (h₁ l hi)
  exact
    { le := sup_le_sup_left (fun _ _ h i ↦ Or.inl (h i)) _
      mem_of_forall := fun x _ h ↦ Or.inr h
      mem_of_last := fun {m} x hx hlast ↦ by
        rcases hx with h | h
        · exact Or.inl h
        obtain ⟨a, ha⟩ := (h (Fin.last m)).resolve_left hlast
        refine Or.inl ⟨0, fun i hi ↦ ?_⟩
        obtain ⟨b, hb⟩ := exists_left_of_hom (x.map (homOfLE (Fin.le_last i))).hom.left ha
        exact absurd (hb.symm.trans hi) (by simp)
      mem_ambient_of_face := fun y b hy hf ↦ by
        rcases hf with hf | hf
        · exact Or.inl (hrim y b hy hf)
        refine Or.inr fun i ↦ ?_
        obtain ⟨j, -, h₂, h₃⟩ := hcases y b hy i
        exact (hf j).elim (fun h ↦ Or.inl (h₂ h)) h₃
      mem_of_face := fun y b hy hf ↦ by
        rcases hf with hf | hf
        · exact Or.inl (hrim y b hy hf)
        refine Or.inr fun i ↦ ?_
        obtain ⟨j, -, h₂, -⟩ := hcases y b hy i
        exact h₂ (hf j) }

/-- The chains that miss a vertex map to the rim. -/
def toRim : (rimPart γ : SSet.{u}) ⟶ (NerveCone.rim K n : SSet.{u}) :=
  Subcomplex.lift ((rimPart γ).ι ≫ nerveMap (base γ)) (by
    rintro d _ ⟨z, rfl⟩
    exact z.2)

/-! ### The maps at the vertex `0` -/

variable {r : ℕ} (ω : Join K (Fin (r + 1)) ⥤ FinPtd.{u})

/-- The semi-inert maps of the cone at the vertex `0`. -/
def atZero : SemiInertAlong (NerveCone.inclZero K r ⋙ ω) ⥤ SemiInertAlong ω where
  obj a := ⟨{ left := (NerveCone.inclZero K r).obj a.obj.left
              right := a.obj.right
              hom := a.obj.hom }, a.property⟩
  map g := ObjectProperty.homMk
    { left := (NerveCone.inclZero K r).map g.hom.left
      right := g.hom.right
      w := g.hom.w }
  map_id _ := ObjectProperty.hom_ext _ (CommaMorphism.ext ((NerveCone.inclZero K r).map_id _) rfl)
  map_comp _ _ := ObjectProperty.hom_ext _
    (CommaMorphism.ext ((NerveCone.inclZero K r).map_comp _ _) rfl)

instance : (atZero ω).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (CommaMorphism.ext
    ((NerveCone.inclZero K r).map_injective (congrArg (fun φ ↦ φ.hom.left) h))
    (congrArg (fun φ ↦ φ.hom.right) h))

instance : (atZero ω).Full where
  map_surjective {a b} g := by
    obtain ⟨f, hf⟩ := (NerveCone.inclZero K r).map_surjective g.hom.left
    refine ⟨ObjectProperty.homMk
      { left := f
        right := g.hom.right
        w := (congrArg (fun φ ↦ ω.map φ ≫ b.obj.hom) hf).trans g.hom.w },
      ObjectProperty.hom_ext _ (CommaMorphism.ext hf rfl)⟩

/-- The maps are distinct. -/
theorem atZero_obj_injective : Function.Injective (atZero ω).obj := by
  rintro ⟨⟨x, T, s⟩, hs⟩ ⟨⟨x', T', s'⟩, hs'⟩ h
  obtain rfl : T = T' := congrArg (fun z ↦ z.obj.right) h
  have e : (NerveCone.inclZero K r).obj x = (NerveCone.inclZero K r).obj x' :=
    congrArg (fun z ↦ z.obj.left) h
  obtain rfl : x = x' := by
    rcases x with a | i <;> rcases x' with a' | i'
    · exact congrArg Join.left (Join.left.inj e)
    · cases e
    · cases e
    · exact congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)
  obtain rfl : s = s' := eq_of_heq (congr_arg_heq (fun z ↦ z.obj.hom) h)
  rfl

end SemiInertAlong

namespace commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

open SemiInertAlong KanExtension NerveCone

/-- The values of modules over an algebra at the semi-inert maps out of their pointed sets. -/
def values {J : Type u} [Category.{0} J] {γ : J ⥤ FinPtd.{u}}
    (c : nerve J ⟶ (commutativeModulesOver q A : SSet.{u})) (hc : c ≫ proj q A = chain γ) :
    nerve (SemiInertAlong γ) ⟶ C :=
  commutativeModules.valueMap q (nerveMap (base γ) ≫ c ≫ (commutativeModulesOver q A).ι)
    (nerveMap (toArrows γ)) ((Category.assoc _ _ _).trans (congrArg (nerveMap (base γ) ≫ ·) hc))

/-- The simplex of algebras under a module over `A` is `A`. -/
theorem toAlgebras_app {d : SimplexCategoryᵒᵖ}
    (x : (commutativeModulesOver q A : SSet.{u}).obj d) :
    (commutativeModules.toAlgebras q).app d x.1 = (SSet.const A).app d x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibre_ι_comp (commutativeModules.toAlgebras q) A) d) x

variable {K : Type u} [Category.{0} K]

/-- A map on a rim extends to the chains of null maps with objects of the index category before
them. -/
theorem exists_lowExtension [InnerFibration q] {n : ℕ} (ω : Join K (Fin (n + 1)) ⥤ FinPtd.{u})
    (f : (rim K n : SSet.{u}) ⟶ (commutativeModulesOver q A : SSet.{u}))
    (hf : f ≫ proj q A = (rim K n).ι ≫ chain ω) :
    ∃ G : (rimPart ω ⊔ lowPart ω : (nerve (SemiInertAlong ω)).Subcomplex).toSSet ⟶ C,
      G ≫ q = Subcomplex.ι _ ≫ ends ω ∧
      (∀ d z (hz : z ∈ (rimPart ω).obj d) h', G.app d ⟨z, Or.inl hz⟩ = commutativeModules.value
        (f.app d ⟨(nerveMap (base ω)).app d z, hz⟩).1 ((nerveMap (toArrows ω)).app d z) h') ∧
      ∀ d z (hz : z ∈ (nullPart ω).obj d), G.app d ⟨z, Or.inr fun i ↦ Or.inl (hz i)⟩ =
        (algebraSection q A).app d ((ends ω).app d z) := by
  have hpair : (toRim ω ≫ f ≫ (commutativeModulesOver q A).ι) ≫
      commutativeModules.toFinPointed q =
        ((rimPart ω).ι ≫ nerveMap (toArrows ω)) ≫ semiInertArrows.source := by
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (toRim ω ≫ ·) ((Category.assoc _ _ _).trans hf)).trans rfl
  let u := commutativeModules.valueMap q (toRim ω ≫ f ≫ (commutativeModulesOver q A).ι)
    ((rimPart ω).ι ≫ nerveMap (toArrows ω)) hpair
  have hR := isReflectClosed ω
  rw [← Subfunctor.range_ι (nullPart ω)] at hR
  obtain ⟨G, hGq, hGu, hGn⟩ := Reflective.exists_lift (nullPart ω).ι hR
    (fun d ↦ Subtype.val_injective) u ((nullPart ω).ι ≫ ends ω ≫ algebraSection q A)
    q (Subcomplex.ι _ ≫ ends ω) (commutativeModules.valueMap_comp _ _ hpair)
    (by
      rw [Category.assoc, Category.assoc, (isOperadMap_algebraSection q A).1]
      rfl)
    fun d x hx ↦ by
      refine Eq.symm ((commutativeModules.value_of_mem_null (f.app d ⟨_, hx⟩).1
        ((nerveMap (toArrows ω)).app d x.1) x.2 _).trans ?_)
      rw [toAlgebras_app]
      rfl
  refine ⟨G, hGq, fun d z hz h' ↦ ?_, fun d z hz ↦ ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hGu d) ⟨z, hz⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hGn d) ⟨z, hz⟩

/-- The semi-inert maps that start at an object of the index category. -/
abbrev isBaseMap {γ : Join K (Fin 1) ⥤ FinPtd.{u}} (a : SemiInertAlong γ) : Prop :=
  isBase a.obj.left

variable {r : ℕ} (ω : Join K (Fin (r + 2)) ⥤ FinPtd.{u})

/-- The semi-inert maps that do not start at the vertex `0`. -/
abbrev isAwayMap (a : SemiInertAlong ω) : Prop :=
  a.obj.left ≠ Join.right 0

variable {ω}

/-- Only maps that start at objects of the index category lie over one that starts at `0`. -/
theorem exists_left_of_isAwayMap {a b : SemiInertAlong ω} (ha : isAwayMap ω a) (f : a ⟶ b)
    (hb : ¬ isAwayMap ω b) : ∃ x, a.obj.left = Join.left x := by
  rcases h : a.obj.left with x | l
  · exact ⟨x, rfl⟩
  · obtain ⟨l', hl, h'⟩ := exists_right_of_hom f.hom.left h
    obtain rfl : l' = 0 := Join.right.inj (h'.symm.trans (not_not.1 hb))
    exact absurd (h.trans (congrArg Join.right (le_antisymm hl (Fin.zero_le _)))) ha

/-- The maps below one that starts at the vertex `0` are those of the cone there. -/
theorem belowMap_atZero_bijective (b : SemiInertAlong (inclZero K (r + 1) ⋙ ω))
    (hb : ¬ isBaseMap b) (hR) :
    Function.Bijective (belowMap (P := isAwayMap ω) (P' := isBaseMap) (atZero ω) b hR).obj := by
  refine ⟨belowMap_obj_injective _ _ _ (atZero_obj_injective ω), fun a ↦
    exists_belowMap_obj_eq _ _ _ a ?_⟩
  have hb' : ¬ isAwayMap ω ((atZero ω).obj b) := not_not.2 (by
    rcases h : b.obj.left with x | i
    · exact absurd ⟨x, h⟩ hb
    · exact congrArg (inclZero K (r + 1)).obj h)
  obtain ⟨x, hx⟩ := exists_left_of_isAwayMap a.left.property a.hom hb'
  obtain ⟨⟨⟨⟨y, T, s⟩, hs⟩, hy⟩, ⟨⟨⟩⟩, f⟩ := a
  change y = Join.left x at hx
  subst hx
  exact ⟨⟨{ left := Join.left x, right := T, hom := s }, hs⟩, ⟨x, rfl⟩, rfl⟩

/-- The cone over a chain that starts at the vertex `0` stays in the rim and the low chains. -/
theorem range_cone_le {m : ℕ} (x : ComposableArrows (SemiInertAlong ω) m)
    (h₀ : ¬ isAwayMap ω (x.obj 0))
    (hx : (x : (nerve (SemiInertAlong ω)) _⦋m⦌) ∈ (rimPart ω ⊔ lowPart ω).obj (op ⦋m⦌)) :
    Subcomplex.range (nerveMap (cone (isAwayMap ω) x)) ≤ rimPart ω ⊔ lowPart ω := by
  have hleft : ∀ a : Below (isAwayMap ω) (x.obj 0), ∃ y, a.left.obj.obj.left = Join.left y :=
    fun a ↦ exists_left_of_isAwayMap a.left.property a.hom h₀
  rintro d _ ⟨z, rfl⟩
  let z' : ComposableArrows (Join (Below (isAwayMap ω) (x.obj 0)) (Fin (m + 1))) d.unop.len := z
  rcases hx with ⟨l, hl⟩ | hx
  · refine Or.inl ⟨l, fun i ↦ ?_⟩
    change ((cone (isAwayMap ω) x).obj (z'.obj i)).obj.left ≠ _
    rcases z'.obj i with a | j
    · obtain ⟨y, hy⟩ := hleft a
      exact fun h ↦ by cases hy.symm.trans h
    · exact hl j
  · refine Or.inr fun i ↦ ?_
    change FinPtd.IsNull ((cone (isAwayMap ω) x).obj (z'.obj i)).obj.hom ∨
      ∃ a, ((cone (isAwayMap ω) x).obj (z'.obj i)).obj.left = Join.left a
    rcases z'.obj i with a | j
    · exact Or.inr (hleft a)
    · exact hx j

/-- **Colimit cones of modules**: a cone of modules is a colimit cone over pointed finite sets as
soon as, at every semi-inert map out of the apex, the values over this map form a colimit cone. -/
theorem isColimitOver_of_values [InnerFibration q] {γ : Join K (Fin 1) ⥤ FinPtd.{u}}
    (c : nerve (Join K (Fin 1)) ⟶ (commutativeModulesOver q A : SSet.{u}))
    (hc : c ≫ proj q A = chain γ)
    (h : ∀ b : SemiInertAlong γ, ¬ isBaseMap b →
      IsColimitOver q (nerveMap (cone isBaseMap (ComposableArrows.mk₀ b)) ≫ values c hc)) :
    IsColimitOver (proj q A) c := by
  intro r f w hf hr
  obtain ⟨ω, rfl⟩ : ∃ ω : Join K (Fin (r + 2)) ⥤ FinPtd.{u}, chain ω = w :=
    ⟨_, nerveMap_functorOfNerveMap w⟩
  obtain rfl : inclZero K (r + 1) ⋙ ω = γ := nerveMap_injective (by
    refine Eq.trans ?_ hc
    rw [← hr, Category.assoc, hf]
    rfl)
  obtain ⟨G₁, hG₁, hrim, hnull⟩ := exists_lowExtension ω f hf
  obtain ⟨G, hG, hGq, -⟩ := exists_extension_single.{0, u} (q := q) (Y := isAwayMap ω)
    (rimPart ω ⊔ lowPart ω) (fun x hx ↦ Or.inl ⟨0, hx⟩) (fun m x h₀ hx ↦ range_cone_le x h₀ hx)
    G₁ (ends ω) hG₁ fun b hb ↦ by
      have hle : Subcomplex.range (nerveMap (cone (isAwayMap ω) (ComposableArrows.mk₀ b))) ≤
          rimPart ω ⊔ lowPart ω :=
        range_cone_le (ComposableArrows.mk₀ b) hb (Or.inl ⟨Fin.last _, fun i hi ↦ by
          have := (not_not.1 hb).symm.trans hi
          exact absurd (congrArg Fin.val (Join.right.inj this)) (by simp)⟩)
      refine ⟨Subcomplex.lift _ hle ≫ G₁, by rw [Category.assoc, hG₁]; rfl, ?_, fun d x hx ↦ rfl⟩
      obtain ⟨b', rfl, hb'⟩ : ∃ b', (atZero ω).obj b' = b ∧ ¬ isBaseMap b' := by
        obtain ⟨⟨l, T, s⟩, hs⟩ := b
        obtain rfl : l = Join.right 0 := not_not.1 hb
        exact ⟨⟨{ left := Join.right 0, right := T, hom := s }, hs⟩, rfl, fun ⟨_, h⟩ ↦ by cases h⟩
      have hR : ∀ a : SemiInertAlong (inclZero K (r + 1) ⋙ ω), isBaseMap a → (a ⟶ b') →
          isAwayMap ω ((atZero ω).obj a) := fun a ⟨x, hx⟩ _ h ↦ by
        have := (congrArg (inclZero K (r + 1)).obj hx).symm.trans h
        cases this
      refine (isColimitOver_comp_iff.{0, u} _ (belowMap_atZero_bijective b' hb' hR)).1 ?_
      refine (congrArg (IsColimitOver q) ?_).mpr (h b' hb')
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      let z' : ComposableArrows (Join (Below isBaseMap b') (Fin 1)) d.unop.len := z
      have e : z' ⋙ Join.mapPair (belowMap (atZero ω) b' hR) (𝟭 (Fin 1)) ⋙
          cone (isAwayMap ω) (ComposableArrows.mk₀ ((atZero ω).obj b')) =
            z' ⋙ cone isBaseMap (ComposableArrows.mk₀ b') ⋙ atZero ω :=
        congrArg (z' ⋙ ·) (mapPair_belowMap_comp_cone (atZero ω) b' hR)
      have hz : (z' ⋙ cone isBaseMap (ComposableArrows.mk₀ b') ⋙ atZero ω :
          ComposableArrows (SemiInertAlong ω) d.unop.len) ∈ (rimPart ω).obj d :=
        nerveMap_inclZero_mem_rim r ((nerveMap (base _)).app d
          (z' ⋙ cone isBaseMap (ComposableArrows.mk₀ b')))
      refine (congrArg (G₁.app d) (Subtype.ext e)).trans ((hrim d _ hz
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf d) ⟨_, hz⟩)).trans
          (commutativeModules.value_congr ?_ rfl _))
      exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hr d)
        ((nerveMap (base _)).app d (z' ⋙ cone isBaseMap (ComposableArrows.mk₀ b'))))
  have hGrim : ∀ d (z : (nerve (SemiInertAlong ω)).obj d) (hz : z ∈ (rimPart ω).obj d) h',
      G.app d z = commutativeModules.value (f.app d ⟨(nerveMap (base ω)).app d z, hz⟩).1
        ((nerveMap (toArrows ω)).app d z) h' := fun d z hz h' ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app hG d) ⟨z, Or.inl hz⟩).trans (hrim d z hz h')
  obtain ⟨φ, hφ, hφA, hφG⟩ := exists_ofFamily (q := q) (γ := ω) (SSet.const A) G hGq
    (fun d z hz ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app hG d)
      ⟨z, Or.inr fun i ↦ Or.inl (hz i)⟩).trans (hnull d z hz))
    fun t z hz hi ↦ by
      have ht : t ∈ (rim K (r + 1)).obj (op ⦋0⦌) := by
        rcases h₀ : (t : ComposableArrows (Join K (Fin (r + 2))) 0).obj 0 with x | l
        · refine ⟨0, fun i ↦ ?_⟩
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact fun h ↦ by cases h₀.symm.trans h
        · obtain ⟨l', hl'⟩ := exists_ne l
          refine ⟨l', fun i ↦ ?_⟩
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact fun h ↦ hl' (Join.right.inj (h₀.symm.trans h)).symm
      have hz' : z ∈ (rimPart ω).obj (op ⦋1⦌) :=
        (congrArg (· ∈ (rim K (r + 1)).obj (op ⦋1⦌)) hz).mpr ((rim K (r + 1)).map _ ht)
      have hft : (f.app _ ⟨(nerveMap (base ω)).app _ z, hz'⟩).1 =
          (commutativeModules q).σ 0 (f.app _ ⟨t, ht⟩).1 :=
        (congrArg (fun y ↦ (f.app (op ⦋1⦌) y).1) (Subtype.ext hz)).trans
          (congrArg Subtype.val (NatTrans.naturality_apply f (SimplexCategory.σ 0).op ⟨t, ht⟩))
      exact (congrArg (IsCoCartesianEdge q) ((hGrim _ z hz'
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf _) ⟨_, hz'⟩)).trans
          (commutativeModules.value_congr hft rfl _))).mpr
        (commutativeModules.isCoCartesianEdge_value _ _ hi _)
  refine ⟨Subcomplex.lift φ (range_le q A φ hφA), ?_, ?_⟩
  · refine (cancel_mono (commutativeModulesOver q A).ι).1 ?_
    refine commutativeModules.hom_ext_value ?_ ?_ fun d k s hx hy ↦ ?_
    · exact (congrArg ((rim K (r + 1)).ι ≫ ·) hφ).trans hf.symm
    · refine (congrArg ((rim K (r + 1)).ι ≫ ·) hφA).trans ?_
      exact (congrArg (f ≫ ·) (fibre_ι_comp (commutativeModules.toAlgebras q) A)).symm
    · have hp : (chain ω).app d k.1 = semiInertArrows.source.app d s :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hφ d) k.1).symm.trans hx
      let p : (matchedPairs (chain ω) semiInertArrows.source : SSet.{u}).obj d := ⟨(k.1, s), hp⟩
      have hs : (nerveMap (toArrows ω)).app d ((ofPairs ω).app d p) = s :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (ofPairs_toArrows ω) d) p
      have hs' := congrArg (semiInertArrows.source.app d) hs
      exact (commutativeModules.value_congr rfl hs.symm _).trans
        ((hφG d ((ofPairs ω).app d p) (hx.trans hs'.symm)).trans
          ((hGrim d ((ofPairs ω).app d p) k.2 (hy.trans hs'.symm)).trans
            (commutativeModules.value_congr rfl hs _)))
  · exact hφ

end commutativeModulesOver

end InfinityCat
