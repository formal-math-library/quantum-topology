import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.Bicharacter
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.NerveIsofibration
import Canon.Lemmas.HigherCat.PointNerve
import Canon.Lemmas.HigherCat.ToComponents

/-!
# The double delooping of the categorical group of a bicharacter

Let `c` be a bicharacter of an abelian group `A` with values in an abelian group `B`. The
groupoid with the elements of `A` as objects and `B` as the automorphisms of each of them is a
braided categorical group, with the braiding `c`. Its double delooping has at the multi-index
`(p, q)` the nerve of the groupoid of the pair functions on `p` steps with values in the twisted
group of `c` on `q` steps whose cocycles are normalised, an arrow being an additive pair function of
functions of pairs whose coboundary takes the one to the other.

## Main definitions and results

* `HigherCat.Bicharacter.Config`: the groupoids.
* `HigherCat.Bicharacter.delooping`: the 3-uple simplicial space, constant in the last direction.
* `HigherCat.Bicharacter.isKMonoidal_delooping`: it is a 2-fold delooping.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bicharacter

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] (c : A →+ A →+ B)

/-- The pair functions on the vertices `P` with values in the twisted group of `c` on `Q` and
normalised cocycles. -/
@[ext]
structure Config (P Q : Type) : Type u where
  /-- The pair function. -/
  g : P → P → Twisted c Q
  isPairFun : IsPairFun g
  φ_self : ∀ p q i, (g p q).φ i i i = 0

namespace Config

variable {c} {P Q P' Q' : Type}

/-- An arrow: an additive pair function of functions of pairs whose coboundary takes the source
to the target. -/
abbrev Hom (s t : Config c P Q) : Type u :=
  {k : P → P → Q → Q → B // IsAddPairFun k ∧
    ∀ p q, t.g p q = s.g p q * Twisted.coboundary (k p q)}

instance : CategoryStruct (Config c P Q) where
  Hom := Hom
  id s := ⟨0, fun _ _ _ => by simp, fun p q => by
    rw [Pi.zero_apply, Pi.zero_apply, Twisted.coboundary_zero, mul_one]⟩
  comp k l := ⟨k.1 + l.1, fun p q r => by
    simp only [Pi.add_apply]
    rw [← k.2.1 p q r, ← l.2.1 p q r]
    abel, fun p q => by
    rw [l.2.2 p q, k.2.2 p q, mul_assoc, ← Twisted.coboundary_add]
    rfl⟩

instance : Category (Config c P Q) where
  id_comp _ := Subtype.ext (zero_add _)
  comp_id _ := Subtype.ext (add_zero _)
  assoc _ _ _ := Subtype.ext (add_assoc _ _ _)

instance : Groupoid (Config c P Q) where
  inv k := ⟨-k.1, fun p q r => by
    simp only [Pi.neg_apply]
    rw [← k.2.1 p q r]
    abel, fun p q => by
    rw [k.2.2 p q, mul_assoc, ← Twisted.coboundary_add, Pi.neg_apply, Pi.neg_apply,
      add_neg_cancel, Twisted.coboundary_zero, mul_one]⟩
  inv_comp _ := Subtype.ext (neg_add_cancel _)
  comp_inv _ := Subtype.ext (add_neg_cancel _)

@[simp] theorem id_val (s : Config c P Q) : (𝟙 s : s ⟶ s).1 = 0 := rfl
@[simp] theorem comp_val {s t r : Config c P Q} (k : s ⟶ t) (l : t ⟶ r) :
    (k ≫ l).1 = k.1 + l.1 := rfl
@[simp] theorem eqToHom_val {s t : Config c P Q} (h : s = t) : (eqToHom h).1 = 0 := by
  subst h
  rfl

/-- Restriction along maps of both sets of vertices. -/
def restrict (f : P' → P) (h : Q' → Q) : Config c P Q ⥤ Config c P' Q' where
  obj s := ⟨fun p q => Twisted.comap h (s.g (f p) (f q)),
    fun p q r => by rw [← map_mul, s.isPairFun], fun _ _ _ => s.φ_self _ _ _⟩
  map {s t} k := ⟨fun p q i j => k.1 (f p) (f q) (h i) (h j),
    fun p q r => funext fun i => funext fun j =>
      congrFun (congrFun (k.2.1 (f p) (f q) (f r)) (h i)) (h j),
    fun p q => by
      show Twisted.comap h (t.g (f p) (f q)) = Twisted.comap h (s.g (f p) (f q)) * _
      rw [k.2.2, map_mul]
      rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem restrict_id : restrict (c := c) (id : P → P) (id : Q → Q) = 𝟭 _ :=
  rfl

theorem restrict_comp {P'' Q'' : Type} (f : P' → P) (h : Q' → Q) (f' : P'' → P') (h' : Q'' → Q') :
    restrict (c := c) (f ∘ f') (h ∘ h') = restrict f h ⋙ restrict f' h' :=
  rfl

/-- With one vertex in the first set, or in the second, all arrows between two pair functions
are equal and exist. -/
theorem exists_unique_hom (hPQ : Subsingleton P ∨ Subsingleton Q) (s t : Config c P Q) :
    Nonempty (Unique (s ⟶ t)) := by
  rcases hPQ with hP | hQ
  · have hg : ∀ r : Config c P Q, ∀ p q, r.g p q = 1 := fun r p q => by
      rw [Subsingleton.elim q p, r.isPairFun.apply_self]
    refine ⟨⟨⟨⟨0, fun _ _ _ => by simp, fun p q => by
      rw [hg, hg, Pi.zero_apply, Pi.zero_apply, Twisted.coboundary_zero, mul_one]⟩⟩,
      fun k => Subtype.ext (funext fun p => funext fun q => ?_)⟩⟩
    show k.1 p q = 0
    rw [Subsingleton.elim q p, k.2.1.apply_self]
  · let k : P → P → Q → Q → B := fun p q i _ =>
      ((s.g p q)⁻¹ * t.g p q).φ i i i
    refine ⟨⟨⟨⟨k, fun p q r => ?_, fun p q => ?_⟩⟩,
      fun l => Subtype.ext (funext fun p => funext fun q => funext fun i => funext fun j => ?_)⟩⟩
    · funext i j
      simp only [k, Pi.add_apply, Twisted.mul_φ, Twisted.inv_φ, Twisted.x_self, map_zero,
        add_zero]
      rw [← s.isPairFun p q r, ← t.isPairFun p q r]
      simp only [Twisted.mul_φ, Twisted.x_self, map_zero, add_zero]
      abel
    · have e := ((s.g p q)⁻¹ * t.g p q).eq_coboundary_of_subsingleton
      exact (eq_mul_of_inv_mul_eq e : _)
    · show l.1 p q i j = k p q i j
      obtain rfl := Subsingleton.elim i j
      simp only [k]
      rw [l.2.2 p q, inv_mul_cancel_left, Twisted.coboundary_φ]
      abel

/-- The pair function of a potential. -/
@[simps]
def ofPotential (h : P → Twisted c Q) (hφ : ∀ p i, (h p).φ i i i = 0) : Config c P Q :=
  ⟨fun p q => (h p)⁻¹ * h q, IsPairFun.of_potential h, fun p q i => by simp [hφ, Twisted.x_self]⟩

/-- An arrow from its values on the pairs that start at one vertex. -/
def homOfRoot {s t : Config c P Q} (o : P) (H : P → Q → Q → B)
    (e : ∀ p, t.g o p = s.g o p * Twisted.coboundary (H p)) : s ⟶ t :=
  ⟨fun p q => -H p + H q, IsAddPairFun.of_potential H, fun p q => by
    have h : Twisted.coboundary (c := c) (-H p + H q) =
        (Twisted.coboundary (H p))⁻¹ * Twisted.coboundary (H q) := by
      rw [eq_inv_mul_iff_mul_eq, ← Twisted.coboundary_add, add_neg_cancel_left]
    have hc := (Twisted.commute_of_x_eq_zero (z := Twisted.coboundary (c := c) (H p)) rfl
      ((s.g o p)⁻¹ * s.g o q)).inv_left
    rw [t.isPairFun.eq_inv_mul o p q, e, e, mul_inv_rev, s.isPairFun.eq_inv_mul o p q, h,
      ← mul_assoc ((s.g o p)⁻¹ * s.g o q), ← hc.eq]
    simp only [mul_assoc]⟩

theorem nonempty (P Q : Type) : Nonempty (Config c P Q) :=
  ⟨⟨fun _ _ => 1, fun _ _ _ => mul_one 1, fun _ _ _ => rfl⟩⟩

/-- With one vertex in the first set, or in the second, there is one pair function and one arrow. -/
theorem isIso_toUnit (hPQ : Subsingleton P ∨ Subsingleton Q) :
    IsIso (toUnit (nerve (Config c P Q))) := by
  have := nonempty (c := c) P Q
  refine isIso_toUnit_nerve _ (fun s t => Config.ext (funext fun p => funext fun q => ?_))
    fun s t => ?_
  · rcases hPQ with hP | hQ
    · rw [Subsingleton.elim q p, s.isPairFun.apply_self, t.isPairFun.apply_self]
    · refine Twisted.ext (funext fun i => funext fun j => ?_)
        (funext fun i => funext fun j => funext fun k => ?_)
      · rw [Subsingleton.elim j i, Twisted.x_self, Twisted.x_self]
      · rw [Subsingleton.elim j i, Subsingleton.elim k i, s.φ_self, t.φ_self]
  · obtain ⟨_⟩ := exists_unique_hom hPQ s t
    infer_instance

variable (c) in
/-- The configurations on `m + l` steps in the first direction, restricted to the first `m` and
to the last `l`. -/
abbrev splitFirst (m l : ℕ) (Q : Type) :
    Config c (Fin (m + l + 1)) Q ⥤ Config c (Fin (m + 1)) Q × Config c (Fin (l + 1)) Q :=
  (restrict (leftVertex m l) id).prod' (restrict (rightVertex m l) id)

theorem isEquivalence_splitFirst (m l : ℕ) (Q : Type) :
    (splitFirst c m l Q).IsEquivalence where
  faithful := ⟨fun {s t k k'} h => Subtype.ext (k.2.1.ext_of_glue k'.2.1
    (fun p q => congrFun (congrFun (congrArg (fun z => z.1.1) h) p) q)
    (fun p q => congrFun (congrFun (congrArg (fun z => z.2.1) h) p) q))⟩
  full := ⟨fun {s t} ⟨k₁, k₂⟩ => by
    obtain ⟨k, hk, hl, hr⟩ := IsAddPairFun.exists_glue k₁.2.1 k₂.2.1
    have e : t.g = fun p q => s.g p q * Twisted.coboundary (k p q) := by
      refine t.isPairFun.ext_of_glue (fun p q r => ?_) (fun p q => ?_) fun p q => ?_
      · show s.g p q * _ * (s.g q r * _) = s.g p r * _
        rw [← s.isPairFun p q r, ← hk p q r, Twisted.coboundary_add,
          (Twisted.commute_of_x_eq_zero (z := Twisted.coboundary (c := c) (k p q)) rfl
            (s.g q r)).mul_mul_mul_comm]
      · rw [hl]
        exact k₁.2.2 p q
      · rw [hr]
        exact k₂.2.2 p q
    exact ⟨⟨k, hk, fun p q => congrFun (congrFun e p) q⟩, Prod.ext
      (Subtype.ext (funext fun p => funext fun q => hl p q))
      (Subtype.ext (funext fun p => funext fun q => hr p q))⟩⟩
  essSurj := ⟨fun ⟨s₁, s₂⟩ => by
    obtain ⟨g, hg, hl, hr⟩ := IsPairFun.exists_glue s₁.isPairFun s₂.isPairFun
    have hφ : ∀ p q i, (g p q).φ i i i = 0 := fun p q i => congrFun (congrFun
      (IsAddPairFun.ext_of_glue (g := fun p q => (g p q).φ i i i) (g' := 0)
        (fun p q r => by simp [← hg p q r, Twisted.x_self]) (fun _ _ _ => by simp)
        (fun p q => by simp [hl, s₁.φ_self]) fun p q => by simp [hr, s₂.φ_self]) p) q
    exact ⟨⟨g, hg, hφ⟩, ⟨eqToIso (Prod.ext
      (Config.ext (funext fun p => funext fun q => hl p q))
      (Config.ext (funext fun p => funext fun q => hr p q)))⟩⟩⟩

variable (c) in
/-- The configurations on `m + l` steps in the second direction, restricted to the first `m` and
to the last `l`. -/
abbrev splitSecond (P : Type) (m l : ℕ) :
    Config c P (Fin (m + l + 1)) ⥤ Config c P (Fin (m + 1)) × Config c P (Fin (l + 1)) :=
  (restrict id (leftVertex m l)).prod' (restrict id (rightVertex m l))

theorem faithful_splitSecond (P : Type) (m l : ℕ) : (splitSecond c P m l).Faithful where
  map_injective {s t k k'} h := by
    refine Subtype.ext (funext fun p => funext fun q => sub_eq_zero.1 ?_)
    refine eq_zero_of_coboundary_eq_one (c := c) ?_ (fun i j => ?_) fun i j => ?_
    · have e : Twisted.coboundary (c := c) (k.1 p q) = Twisted.coboundary (k'.1 p q) :=
        mul_left_cancel ((k.2.2 p q).symm.trans (k'.2.2 p q))
      rw [sub_eq_add_neg, Twisted.coboundary_add, e, ← Twisted.coboundary_add, add_neg_cancel,
        Twisted.coboundary_zero]
    · exact sub_eq_zero.2
        (congrFun (congrFun (congrFun (congrFun (congrArg (fun z => z.1.1) h) p) q) i) j)
    · exact sub_eq_zero.2
        (congrFun (congrFun (congrFun (congrFun (congrArg (fun z => z.2.1) h) p) q) i) j)

theorem full_splitSecond (o : P) (m l : ℕ) : (splitSecond c P m l).Full where
  map_surjective {s t} := fun ⟨k₁, k₂⟩ => by
    -- the two sides agree at the common vertex
    have hmid : ∀ p q, k₁.1 p q (Fin.last m) (Fin.last m) = k₂.1 p q 0 0 := fun p q => by
      have h1 := congrArg (fun a => a.φ (Fin.last m) (Fin.last m) (Fin.last m)) (k₁.2.2 p q)
      have h2 := congrArg (fun a => a.φ 0 0 0) (k₂.2.2 p q)
      simp [splitSecond, restrict, Twisted.x_self] at h1 h2
      rw [leftVertex_last] at h1
      exact add_left_cancel (h1.symm.trans h2)
    let h : P → Fin (m + l + 1) → Fin (m + l + 1) → B := fun p =>
      gluePair (k₁.1 o p) (k₂.1 o p)
    let k₀ : P → P → Fin (m + l + 1) → Fin (m + l + 1) → B := fun p q => -h p + h q
    have hk₀ : IsAddPairFun k₀ := IsAddPairFun.of_potential h
    have h₀l : ∀ p q i j, k₀ p q (leftVertex m l i) (leftVertex m l j) = k₁.1 p q i j := by
      intro p q i j
      simp only [k₀, h, Pi.add_apply, Pi.neg_apply, gluePair_left]
      exact (congrFun (congrFun (k₁.2.1.eq_neg_add o p q) i) j).symm
    have h₀r : ∀ p q i j, k₀ p q (rightVertex m l i) (rightVertex m l j) = k₂.1 p q i j := by
      intro p q i j
      simp only [k₀, h, Pi.add_apply, Pi.neg_apply, gluePair_right _ _ (hmid o _)]
      exact (congrFun (congrFun (k₂.2.1.eq_neg_add o p q) i) j).symm
    -- what is left is trivial on both sides
    let d : P → P → Twisted c (Fin (m + l + 1)) := fun p q =>
      (s.g p q * Twisted.coboundary (k₀ p q))⁻¹ * t.g p q
    have hd : ∀ p q, Twisted.comap (leftVertex m l) (d p q) = 1 ∧
        Twisted.comap (rightVertex m l) (d p q) = 1 := by
      intro p q
      constructor
      · rw [map_mul, map_inv, inv_mul_eq_one, map_mul, Twisted.comap_coboundary]
        simp only [h₀l]
        exact (k₁.2.2 p q).symm
      · rw [map_mul, map_inv, inv_mul_eq_one, map_mul, Twisted.comap_coboundary]
        simp only [h₀r]
        exact (k₂.2.2 p q).symm
    have hd' : ∀ p q r, d p q * d q r = d p r := by
      intro p q r
      have hz := fun a b => (Twisted.eq_coboundary_of_comap_eq_one (hd a b).1 (hd a b).2).1
      have hx : (d p q).x = 0 := by rw [hz p q]; rfl
      have e : ∀ a b, t.g a b = s.g a b * Twisted.coboundary (k₀ a b) * d a b := fun a b =>
        (mul_inv_cancel_left _ _).symm
      refine mul_left_cancel (a := s.g p r * Twisted.coboundary (k₀ p r)) ?_
      rw [← e p r, ← t.isPairFun p q r, e p q, e q r, ← s.isPairFun p q r, ← hk₀ p q r,
        Twisted.coboundary_add]
      have c1 : ∀ a, Commute (d p q) a := Twisted.commute_of_x_eq_zero hx
      have c2 : ∀ a, Commute (Twisted.coboundary (c := c) (k₀ p q)) a :=
        Twisted.commute_of_x_eq_zero rfl
      calc s.g p q * s.g q r * (Twisted.coboundary (k₀ p q) * Twisted.coboundary (k₀ q r)) *
            (d p q * d q r)
          = s.g p q * (s.g q r * Twisted.coboundary (k₀ p q)) * Twisted.coboundary (k₀ q r) *
              d p q * d q r := by simp only [mul_assoc]
        _ = s.g p q * (Twisted.coboundary (k₀ p q) * s.g q r) *
              (Twisted.coboundary (k₀ q r) * d p q) * d q r := by
            rw [(c2 (s.g q r)).eq]; simp only [mul_assoc]
        _ = s.g p q * Twisted.coboundary (k₀ p q) * ((s.g q r) * d p q) *
              Twisted.coboundary (k₀ q r) * d q r := by
            rw [← (c1 (Twisted.coboundary (k₀ q r))).eq]; simp only [mul_assoc]
        _ = _ := by rw [← (c1 (s.g q r)).eq]; simp only [mul_assoc]
    let θ : P → P → Fin (m + l + 1) → Fin (m + l + 1) → B := fun p q i j =>
      (d p q).φ i j (leftVertex m l (Fin.last m))
    have hθ : ∀ p q, d p q = Twisted.coboundary (θ p q) := fun p q =>
      (Twisted.eq_coboundary_of_comap_eq_one (hd p q).1 (hd p q).2).1
    refine ⟨⟨fun p q => k₀ p q + θ p q, fun p q r => ?_, fun p q => ?_⟩, Prod.ext
      (Subtype.ext (funext fun p => funext fun q => funext fun i => funext fun j => ?_))
      (Subtype.ext (funext fun p => funext fun q => funext fun i => funext fun j => ?_))⟩
    · have hθadd : θ p q + θ q r = θ p r := by
        funext i j
        have hx : ∀ a b, (d a b).x = 0 := fun a b => by rw [hθ a b]; rfl
        have := congrArg (fun a => a.φ i j (leftVertex m l (Fin.last m))) (hd' p q r)
        simpa [θ, hx] using this
      dsimp only
      rw [← hk₀ p q r, ← hθadd]
      abel
    · rw [Twisted.coboundary_add, ← hθ, ← mul_assoc, mul_inv_cancel_left]
    · show k₀ p q _ _ + θ p q _ _ = _
      rw [h₀l]
      exact add_eq_left.2 ((Twisted.eq_coboundary_of_comap_eq_one (hd p q).1 (hd p q).2).2.1 i j)
    · show k₀ p q _ _ + θ p q _ _ = _
      rw [h₀r]
      exact add_eq_left.2 ((Twisted.eq_coboundary_of_comap_eq_one (hd p q).1 (hd p q).2).2.2 i j)

theorem essSurj_splitSecond (o : P) (m l : ℕ) : (splitSecond c P m l).EssSurj where
  mem_essImage := fun ⟨s₁, s₂⟩ => by
    choose h hl hr using fun p => Twisted.exists_glue (s₁.g o p) (s₂.g o p)
      ((s₁.φ_self o p _).trans (s₂.φ_self o p 0).symm)
    refine ⟨ofPotential h fun p i => ?_, ⟨eqToIso (Prod.ext
      (Config.ext (funext fun p => funext fun q => ?_))
      (Config.ext (funext fun p => funext fun q => ?_)))⟩⟩
    · rcases exists_leftVertex_or_rightVertex i with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact (congrArg (fun z => z.φ a a a) (hl p)).trans (s₁.φ_self o p a)
      · exact (congrArg (fun z => z.φ b b b) (hr p)).trans (s₂.φ_self o p b)
    · show Twisted.comap (leftVertex m l) ((h p)⁻¹ * h q) = _
      rw [map_mul, map_inv, hl, hl, ← s₁.isPairFun.eq_inv_mul]
    · show Twisted.comap (rightVertex m l) ((h p)⁻¹ * h q) = _
      rw [map_mul, map_inv, hr, hr, ← s₂.isPairFun.eq_inv_mul]

end Config

/-! ### The diagram -/

/-- The groupoids of configurations at the multi-indices of length two. -/
def configDiagram : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Cat.{u, u} where
  obj x := Cat.of (Config c (Fin ((x.unop 0).len + 1)) (Fin ((x.unop 1).len + 1)))
  map f := (Config.restrict (f.unop 0).toOrderHom (f.unop 1).toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The 2-uple simplicial space of nerves of the groupoids of configurations. -/
def bisimplicial : NUpleSimplicialSpace.{u} 2 :=
  configDiagram c ⋙ nerveFunctor

/-- The double delooping of the categorical group of the bicharacter `c`, a 3-uple simplicial
space that is constant in its last direction. -/
def delooping : NUpleSimplicialSpace.{u} (2 + 1) :=
  (bisimplicial c).extension

/-! ### Deloopings constant in the last direction -/

/-- A k-uple Segal space with Kan levels whose levels with an entry `⦋0⦌` are points is, extended by
a constant direction, a k-fold delooping. -/
theorem _root_.HigherCat.isKMonoidal_extension {k : ℕ} {Y : NUpleSimplicialSpace.{u} k}
    (hS : IsNUpleSegal Y) (hK : ∀ x, SSet.KanComplex (Y.obj (op x)))
    (hpt : ∀ (x : Fin k → SimplexCategory) (i : Fin k), x i = ⦋0⦌ →
      IsIso (toUnit (Y.obj (op x)))) :
    IsKMonoidal k 0 Y.extension := by
  have h0 : ∀ (x : Fin k → SimplexCategory) (i : Fin k), x i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (Y.obj (op x))) := fun x i h =>
    have := hpt x i h
    isWeakEquivalence_of_isIso _
  have hz : ∀ (i : Fin k) (K z : Fin (k + 1) → SimplexCategory), IsWeakEquivalence
      (toUnit (((freezeFunctor i.castSucc K).op ⋙ Y.extension).obj (op z))) := by
    intro i K z
    exact h0 _ i (show (freezeFunctor i.castSucc K).obj z i.castSucc = ⦋0⦌ by
      rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl])
  have hmap : ∀ (i : Fin k) (K : Fin (k + 1) → SimplexCategory) {x y} (f : x ⟶ y),
      IsWeakEquivalence (((freezeFunctor i.castSucc K).op ⋙ Y.extension).map f) := by
    intro i K x y f
    refine IsWeakEquivalence.of_comp_right (hz i K y.unop) ?_
    rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    exact hz i K x.unop
  have hlast : ∀ K : Fin (k + 1) → SimplexCategory, freezeFunctor (Fin.last k) K ⋙ initFunctor k =
      (Functor.const _).obj fun j => K j.castSucc := fun K => by
    refine Functor.pi_ext _ _ fun j => ?_
    rw [Functor.assoc, initFunctor, Functor.pi'_eval, freezeFunctor, Functor.pi'_eval,
      if_pos (Fin.castSucc_lt_last j)]
    rfl
  have hslice : ∀ K : Fin (k + 1) → SimplexCategory, Y.extension.slice (Fin.last k) K =
      (Functor.const SimplexCategoryᵒᵖ).obj (Y.obj (op fun j => K j.castSucc)) := fun K => by
    have e : sliceFunctor (Fin.last k) K ⋙ initFunctor k =
        (Functor.const _).obj fun j => K j.castSucc := by
      refine Functor.pi_ext _ _ fun j => ?_
      rw [Functor.assoc, initFunctor, Functor.pi'_eval, sliceFunctor, Functor.pi'_eval,
        if_neg (Fin.castSucc_lt_last j).ne]
      rfl
    show (sliceFunctor (Fin.last k) K ⋙ initFunctor k).op ⋙ Y = _
    rw [e]
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq (Y.map_id _)
  refine ⟨⟨⟨fun i K => ?_, fun i K => ?_⟩, fun K => hK _, fun i hi K => ?_, fun i hi => ?_⟩,
    fun j hj i hi K => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      rw [hslice]
      exact ((isCompleteSegalSpace_const_iff _).2 (hK _)).1
    | cast i =>
      have e : sliceFunctor i.castSucc K ⋙ initFunctor k =
          sliceFunctor i fun j => K j.castSucc := by
        refine Functor.pi_ext _ _ fun j => ?_
        rw [Functor.assoc, initFunctor, Functor.pi'_eval, sliceFunctor, Functor.pi'_eval,
          sliceFunctor, Functor.pi'_eval]
        simp only [Fin.castSucc_inj]
      show IsSegalSpace ((sliceFunctor i.castSucc K ⋙ initFunctor k).op ⋙ Y)
      rw [e]
      exact hS i _
  · intro x
    induction i using Fin.lastCases with
    | last =>
      show IsWeakEquivalence (((freezeFunctor (Fin.last k) K ⋙ initFunctor k).op ⋙ Y).map _)
      rw [hlast]
      show IsWeakEquivalence (Y.map (𝟙 _))
      rw [Y.map_id]
      exact isWeakEquivalence_id _
    | cast i => exact hmap i K _
  · obtain rfl : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [hslice]
    exact (isCompleteSegalSpace_const_iff _).2 (hK _)
  · obtain ⟨i, rfl⟩ : ∃ a : Fin k, a.castSucc = i :=
      ⟨⟨i, by omega⟩, Fin.ext rfl⟩
    refine (satisfiesSC_iff_isWeakEquivalence _ _).2 fun K => ⟨⟨PUnit, ?_⟩, fun x => ?_⟩
    · refine ⟨discreteHomEquiv.symm fun _ => PUnit.unit, IsWeakEquivalence.of_comp_right
        ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_⟩
      rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact hz i K _
    · exact hmap i K (toZero x).op
  · obtain ⟨a, rfl⟩ : ∃ a : Fin k, a.castSucc = i := ⟨⟨i, by omega⟩, Fin.ext rfl⟩
    exact hz a _ K

variable {c}

/-- A simplicial object in groupoids with a weakly contractible `0`-th nerve whose two
restrictions to the parts of `m + l` steps form an equivalence has nerves forming a Segal
space. -/
theorem _root_.HigherCat.isSegalSpace_nerve_of_isEquivalence
    (T : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) (hT : ∀ x, SSet.KanComplex (nerve (T.obj x)))
    (h0 : IsWeakEquivalence (toUnit (nerve (T.obj (op ⦋0⦌)))))
    (h : ∀ m l : ℕ,
      ((T.map (SimplexCategory.subinterval (n := m + l) 0 m (by omega)).op).toFunctor.prod'
        (T.map (SimplexCategory.subinterval (n := m + l) m l le_rfl).op).toFunctor).IsEquivalence) :
    IsSegalSpace (T ⋙ nerveFunctor) := by
  refine ⟨fun l => hT _, fun m l => ?_⟩
  have k₁ : SSet.KanComplex ((T ⋙ nerveFunctor) _⦋m⦌) := hT _
  have k₂ : SSet.KanComplex ((T ⋙ nerveFunctor) _⦋l⦌) := hT _
  have k₀ : SSet.KanComplex ((T ⋙ nerveFunctor) _⦋0⦌) := hT _
  refine IsHomotopyPullback.of_isWeakEquivalence_lift_tensor h0
    (map_subinterval_comp_map_const _ m l) ?_
  have := h m l
  exact (isWeakEquivalence_nerveMap_of_isEquivalence
    ((T.map (SimplexCategory.subinterval (n := m + l) 0 m _).op).toFunctor.prod'
      (T.map (SimplexCategory.subinterval (n := m + l) m l le_rfl).op).toFunctor)).comp
    (isWeakEquivalence_of_isIso (nerveProdIso _ _).hom)

theorem subinterval_left (m l : ℕ) :
    ((SimplexCategory.subinterval (n := m + l) 0 m (by omega)).toOrderHom :
      Fin (m + 1) → Fin (m + l + 1)) = leftVertex m l :=
  funext fun i => Fin.ext (by simp [SimplexCategory.subinterval, leftVertex])

theorem subinterval_right (m l : ℕ) :
    ((SimplexCategory.subinterval (n := m + l) m l le_rfl).toOrderHom :
      Fin (l + 1) → Fin (m + l + 1)) = rightVertex m l :=
  funext fun i => Fin.ext (by simp [SimplexCategory.subinterval, rightVertex, add_comm])

theorem isIso_toUnit_bisimplicial (x : Fin 2 → SimplexCategory) (i : Fin 2)
    (hi : x i = ⦋0⦌) : IsIso (toUnit ((bisimplicial c).obj (op x))) := by
  refine Config.isIso_toUnit ?_
  fin_cases i
  · exact .inl (show Subsingleton (Fin ((x 0).len + 1)) by
      rw [show x 0 = ⦋0⦌ from hi]; exact inferInstanceAs (Subsingleton (Fin 1)))
  · exact .inr (show Subsingleton (Fin ((x 1).len + 1)) by
      rw [show x 1 = ⦋0⦌ from hi]; exact inferInstanceAs (Subsingleton (Fin 1)))

theorem isNUpleSegal_bisimplicial : IsNUpleSegal (bisimplicial c) := fun i x => by
  have hT : ∀ y, SSet.KanComplex (nerve (((sliceFunctor i x).op ⋙ configDiagram c).obj y)) :=
    fun _ => kanComplex_nerve_of_groupoid (Config c _ _)
  have h0 : IsWeakEquivalence
      (toUnit (nerve (((sliceFunctor i x).op ⋙ configDiagram c).obj (op ⦋0⦌)))) :=
    @isWeakEquivalence_of_isIso _ _ _ (isIso_toUnit_bisimplicial _ i (by
      show (if i = i then 𝟭 SimplexCategory else _).obj ⦋0⦌ = ⦋0⦌
      rw [if_pos rfl]
      rfl))
  refine isSegalSpace_nerve_of_isEquivalence _ hT h0 fun m l => ?_
  fin_cases i
  · show ((Config.restrict (c := c)
      ((SimplexCategory.subinterval (n := m + l) 0 m (by omega)).toOrderHom :
        Fin (m + 1) → Fin (m + l + 1))
      (id : Fin ((x 1).len + 1) → _)).prod' (Config.restrict
      ((SimplexCategory.subinterval (n := m + l) m l le_rfl).toOrderHom :
        Fin (l + 1) → Fin (m + l + 1))
      (id : Fin ((x 1).len + 1) → _))).IsEquivalence
    rw [subinterval_left, subinterval_right]
    exact Config.isEquivalence_splitFirst m l _
  · show ((Config.restrict (c := c) (id : Fin ((x 0).len + 1) → _)
      ((SimplexCategory.subinterval (n := m + l) 0 m (by omega)).toOrderHom :
        Fin (m + 1) → Fin (m + l + 1))).prod' (Config.restrict
      (id : Fin ((x 0).len + 1) → _)
      ((SimplexCategory.subinterval (n := m + l) m l le_rfl).toOrderHom :
        Fin (l + 1) → Fin (m + l + 1)))).IsEquivalence
    rw [subinterval_left, subinterval_right]
    exact { faithful := Config.faithful_splitSecond _ m l
            full := Config.full_splitSecond 0 m l
            essSurj := Config.essSurj_splitSecond 0 m l }

/-- The double delooping of the categorical group of a bicharacter is a 2-fold delooping. -/
theorem isKMonoidal_delooping : IsKMonoidal 2 0 (delooping c) :=
  isKMonoidal_extension isNUpleSegal_bisimplicial
    (fun _ => kanComplex_nerve_of_groupoid (Config c _ _)) isIso_toUnit_bisimplicial

end HigherCat.Bicharacter
