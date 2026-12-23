/-
The group of link-homotopy classes of configurations.
-/
import Canon.Lemmas.LinkHomotopy.Braid
import Canon.Lemmas.LinkHomotopy.Inverse

/-!
# The group of classes of configurations

The configurations over points of the open disc, up to link homotopy, form a group under stacking,
into which the classes of string links map injectively.  A loop at one of the points, off the
others, gives the class of the configuration in which that strand follows the loop while the
others are vertical.  An injective map of the closed disc into itself carries classes to classes.

## Main definitions and results

* `LinkHomotopy.ConfigClass p`: the group of classes of configurations.
* `LinkHomotopy.configClassHom`: the injective homomorphism from the classes of string links.
* `LinkHomotopy.loopConfigClass`: the class of a loop, multiplicative and invariant under
  homotopy off the other points.
* `LinkHomotopy.ConfigClass.mapHom`: the homomorphism induced by an injective map of the disc.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres HomotopyClass cylinder)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p q : Fin n ↪ openDisc}

/-- The points of a string link lie in the open disc. -/
theorem centres_mem_ball (p : Fin n ↪ openDisc) (i : Fin n) :
    centres p i ∈ Metric.ball (0 : ℂ) 1 :=
  (p i).2

/-- The points of a string link are distinct. -/
theorem centres_injective (p : Fin n ↪ openDisc) : Injective (centres p) :=
  Subtype.val_injective.comp p.injective

/-- The straight configuration over the points of a string link. -/
def straightConfig (p : Fin n ↪ openDisc) : Config (centres p) :=
  Config.straight (centres p) (fun i => Metric.ball_subset_closedBall (centres_mem_ball p i))
    (centres_injective p)

/-- Link homotopy as an equivalence relation on configurations. -/
def configSetoid (p : Fin n ↪ openDisc) : Setoid (Config (centres p)) where
  r := Config.Homotopic
  iseqv := ⟨Config.Homotopic.refl, Config.Homotopic.symm, Config.Homotopic.trans⟩

/-- The link-homotopy classes of configurations over the points `p`. -/
def ConfigClass (p : Fin n ↪ openDisc) : Type :=
  Quotient (configSetoid p)

namespace ConfigClass

/-- The class of a configuration. -/
def mk (c : Config (centres p)) : ConfigClass p :=
  Quotient.mk _ c

/-- Equal classes mean link-homotopic configurations. -/
theorem mk_eq_mk_iff {c d : Config (centres p)} : mk c = mk d ↔ c.Homotopic d :=
  Quotient.eq (r := configSetoid p)

/-- Every class is the class of a configuration. -/
theorem exists_mk_eq (a : ConfigClass p) : ∃ c, mk c = a :=
  Quotient.exists_rep a

/-- Classes of configurations form a group under stacking, reflection giving the inverses. -/
instance : Group (ConfigClass p) where
  mul := Quotient.map₂ Config.stack fun _ _ h _ _ h' => h.stack h'
  one := mk (straightConfig p)
  inv := Quotient.map Config.reflect fun _ _ h => h.reflect
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with | h c₁ => ?_
    induction b using Quotient.inductionOn with | h c₂ => ?_
    induction c using Quotient.inductionOn with | h c₃ => ?_
    exact Quotient.sound (Config.stack_assoc c₁ c₂ c₃)
  one_mul a := by
    induction a using Quotient.inductionOn with | h c => ?_
    exact Quotient.sound (Config.straight_stack c _ _)
  mul_one a := by
    induction a using Quotient.inductionOn with | h c => ?_
    exact Quotient.sound (Config.stack_straight c _ _)
  inv_mul_cancel a := by
    induction a using Quotient.inductionOn with | h c => ?_
    refine Quotient.sound (?_ : (c.reflect.stack c).Homotopic (straightConfig p))
    simpa [Config.reflect_reflect, straightConfig] using Config.stack_reflect_homotopic_straight
      (centres_mem_ball p) (centres_injective p) c.reflect

/-- The product of two classes is the class of the stack. -/
theorem mk_mul_mk (c d : Config (centres p)) : mk c * mk d = mk (c.stack d) :=
  rfl

/-- The identity is the class of the straight configuration. -/
theorem one_def : (1 : ConfigClass p) = mk (straightConfig p) :=
  rfl

/-- The image of a configuration under an injective map of the closed disc that sends the points
of `p` to those of `q`. -/
def mapConfig (φ : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1))
    (hφ : Injective φ) (hpq : ∀ i (z : Metric.closedBall (0 : ℂ) 1), (z : ℂ) = centres p i → (φ z : ℂ) = centres q i)
    (c : Config (centres p)) : Config (centres q) where
  path i :=
    { toFun := fun t => ((φ ⟨(c.path i t).1, (c.mem i t).1⟩ : ℂ), (c.path i t).2)
      continuous_toFun := (continuous_subtype_val.comp (φ.continuous.comp
        ((continuous_fst.comp (c.path i).continuous).subtype_mk _))).prodMk
          (continuous_snd.comp (c.path i).continuous)
      source' := Prod.ext (hpq i _ (congrArg Prod.fst (c.path i).source))
        (congrArg Prod.snd (c.path i).source :)
      target' := Prod.ext (hpq i _ (congrArg Prod.fst (c.path i).target))
        (congrArg Prod.snd (c.path i).target :) }
  mem i t := ⟨(φ _).2, (c.mem i t).2⟩
  height_mem i t h0 h1 := c.height_mem i t h0 h1
  path_ne i j hij s t e := c.path_ne i j hij s t <|
    Prod.ext (congrArg Subtype.val (hφ (Subtype.ext (congrArg Prod.fst e :))) :)
      (congrArg Prod.snd e :)

/-- The homomorphism of classes induced by an injective map of the closed disc. -/
def mapHom (φ : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1))
    (hφ : Injective φ) (hpq : ∀ i (z : Metric.closedBall (0 : ℂ) 1), (z : ℂ) = centres p i → (φ z : ℂ) = centres q i) :
    ConfigClass p →* ConfigClass q where
  toFun := Quotient.map (mapConfig φ hφ hpq) fun c c' h => by
    obtain ⟨C, hC, rfl, rfl⟩ := Config.Homotopic.exists_family h
    exact Config.homotopic_of_family (fun t => mapConfig φ hφ hpq (C t)) fun i =>
      (continuous_subtype_val.comp (φ.continuous.comp
        ((continuous_fst.comp (hC i)).subtype_mk fun z => ((C z.1).mem i z.2).1))).prodMk
          (continuous_snd.comp (hC i))
  map_one' := congrArg mk (Config.ext fun i t => Prod.ext (hpq i _ rfl) rfl)
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h c => ?_
    induction b using Quotient.inductionOn with | h d => ?_
    refine congrArg mk (Config.ext fun i t => ?_)
    rcases le_or_gt (t : ℝ) (1 / 2) with h | h
    · let s : I := ⟨2 * t, by linarith [t.2.1], by linarith⟩
      rw [Config.stack_path_of_le (mapConfig φ hφ hpq c) (mapConfig φ hφ hpq d) i h (s := s) rfl]
      have e := Config.stack_path_of_le c d i h (s := s) rfl
      exact Prod.ext (congrArg (fun z => (φ z : ℂ)) (Subtype.ext (congrArg Prod.fst e :)))
        (congrArg Prod.snd e :)
    · let s : I := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩
      rw [Config.stack_path_of_lt (mapConfig φ hφ hpq c) (mapConfig φ hφ hpq d) i h (s := s) rfl]
      have e := Config.stack_path_of_lt c d i h (s := s) rfl
      exact Prod.ext (congrArg (fun z => (φ z : ℂ)) (Subtype.ext (congrArg Prod.fst e :)))
        (congrArg Prod.snd e :)

end ConfigClass

/-- The homomorphism from the classes of string links to the classes of configurations. -/
def configClassHom (p : Fin n ↪ openDisc) : HomotopyClass p →* ConfigClass p where
  toFun := Quotient.lift (fun γ => ConfigClass.mk (Config.ofDisc γ))
    fun _ _ h => ConfigClass.mk_eq_mk_iff.2 (Config.homotopic_ofDisc_iff.2 h)
  map_one' := congrArg ConfigClass.mk (Config.ofDisc_trivial p)
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h γ => ?_
    induction b using Quotient.inductionOn with | h δ => ?_
    exact congrArg ConfigClass.mk (Config.ofDisc_stack γ δ)

/-- The value on the class of a string link. -/
theorem configClassHom_mk (γ : DiscStringLink p) :
    configClassHom p (HomotopyClass.mk γ) = ConfigClass.mk (Config.ofDisc γ) :=
  rfl

/-- The classes of string links map injectively to those of configurations. -/
theorem configClassHom_injective (p : Fin n ↪ openDisc) : Injective (configClassHom p) := by
  intro a b h
  obtain ⟨γ, rfl⟩ := a.exists_mk_eq
  obtain ⟨δ, rfl⟩ := b.exists_mk_eq
  exact HomotopyClass.mk_eq_mk_iff.2
    (Config.homotopic_ofDisc_iff.1 (ConfigClass.mk_eq_mk_iff.1 h))

/-- The closed disc without the points of `p` other than the `k`-th. -/
def otherFree (p : Fin n ↪ openDisc) (k : Fin n) : Set ℂ :=
  Metric.closedBall 0 1 \ centres p '' {k}ᶜ

/-- The configuration in which the `k`-th strand follows a loop and the others are vertical. -/
def loopConfig (k : Fin n) (l : Path (centres p k) (centres p k))
    (hl : ∀ t, l t ∈ otherFree p k) : Config (centres p) :=
  Config.ofPlanar
    (fun i => if i = k then l.toContinuousMap else ContinuousMap.const I (centres p i))
    (fun i => by rcases eq_or_ne i k with rfl | h <;> simp [*])
    (fun i => by rcases eq_or_ne i k with rfl | h <;> simp [*])
    (fun i t => by
      rcases eq_or_ne i k with rfl | h
      · simpa using (hl t).1
      · simpa [h] using Metric.ball_subset_closedBall (centres_mem_ball p i))
    fun i j hij t => by
      rcases eq_or_ne i k with rfl | hi
      · simpa [hij.symm] using fun e => (hl t).2 ⟨j, hij.symm, e.symm⟩
      rcases eq_or_ne j k with rfl | hj
      · simpa [hij] using fun e => (hl t).2 ⟨i, hij, e⟩
      · simpa [hi, hj] using (centres_injective p).ne hij

/-- The class of the configuration in which the `k`-th strand follows a loop. -/
def loopConfigClass (k : Fin n) (l : Path (centres p k) (centres p k))
    (hl : ∀ t, l t ∈ otherFree p k) : ConfigClass p :=
  ConfigClass.mk (loopConfig k l hl)

/-- The moving strand of a loop configuration. -/
theorem loopConfig_path_self (k : Fin n) (l : Path (centres p k) (centres p k))
    (hl : ∀ t, l t ∈ otherFree p k) (t : I) :
    (loopConfig k l hl).path k t = (l t, (t : ℝ)) := by
  simp [loopConfig, Config.ofPlanar]

/-- The vertical strands of a loop configuration. -/
theorem loopConfig_path_of_ne {k i : Fin n} (l : Path (centres p k) (centres p k))
    (hl : ∀ t, l t ∈ otherFree p k) (h : i ≠ k) (t : I) :
    (loopConfig k l hl).path i t = (centres p i, (t : ℝ)) := by
  simp [loopConfig, Config.ofPlanar, h]

/-- Configurations whose other strands stand over their points have the class of the horizontal
part of the moving strand. -/
theorem mk_eq_loopConfigClass {c : Config (centres p)} {k : Fin n}
    (hs : ∀ j, j ≠ k → ∀ t, (c.path j t).1 = centres p j)
    {l : Path (centres p k) (centres p k)} (h : (c.horizontal k).HomotopicIn (otherFree p k) l) :
    ConfigClass.mk c = loopConfigClass k l h.mem_right := by
  refine ConfigClass.mk_eq_mk_iff.2 (Config.homotopic_of_horizontal (centres_injective p) hs
    (fun j hj t => congrArg Prod.fst (loopConfig_path_of_ne l h.mem_right hj t)) ?_)
  have e : (loopConfig k l h.mem_right).horizontal k = l :=
    Path.ext (funext fun t => congrArg Prod.fst (loopConfig_path_self k l h.mem_right t))
  rwa [e]

/-- Homotopic loops have the same class. -/
theorem loopConfigClass_congr {k : Fin n} {l l' : Path (centres p k) (centres p k)}
    (h : l.HomotopicIn (otherFree p k) l') :
    loopConfigClass k l h.mem_left = loopConfigClass k l' h.mem_right := by
  refine mk_eq_loopConfigClass
    (fun j hj t => congrArg Prod.fst (loopConfig_path_of_ne l h.mem_left hj t)) ?_
  have e : (loopConfig k l h.mem_left).horizontal k = l :=
    Path.ext (funext fun t => congrArg Prod.fst (loopConfig_path_self k l h.mem_left t))
  rwa [e]

/-- The class of a concatenation of loops is the product of the classes. -/
theorem loopConfigClass_trans {k : Fin n} {l l' : Path (centres p k) (centres p k)}
    (hl : ∀ t, l t ∈ otherFree p k) (hl' : ∀ t, l' t ∈ otherFree p k) :
    loopConfigClass k (l.trans l') (Path.trans_mem hl hl') =
      loopConfigClass k l hl * loopConfigClass k l' hl' := by
  rw [loopConfigClass, loopConfigClass, loopConfigClass, ConfigClass.mk_mul_mk]
  refine congrArg ConfigClass.mk (Config.ext fun i t => ?_)
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · rw [Config.stack_path_of_le _ _ i h (s := ⟨2 * t, by linarith [t.2.1], by linarith⟩) rfl]
    rcases eq_or_ne i k with rfl | hi
    · rw [loopConfig_path_self, loopConfig_path_self, Path.trans_apply, dif_pos h]
      exact Prod.ext rfl (by simp [Config.lower])
    · rw [loopConfig_path_of_ne _ _ hi, loopConfig_path_of_ne _ _ hi]
      exact Prod.ext rfl (by simp [Config.lower])
  · rw [Config.stack_path_of_lt _ _ i h
      (s := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩) rfl]
    rcases eq_or_ne i k with rfl | hi
    · rw [loopConfig_path_self, loopConfig_path_self, Path.trans_apply, dif_neg (not_le.2 h)]
      exact Prod.ext rfl (by simp [Config.upper]; ring)
    · rw [loopConfig_path_of_ne _ _ hi, loopConfig_path_of_ne _ _ hi]
      exact Prod.ext rfl (by simp [Config.upper]; ring)

/-- The constant loop has the trivial class. -/
theorem loopConfigClass_refl (k : Fin n) (h : ∀ t, Path.refl (centres p k) t ∈ otherFree p k) :
    loopConfigClass k (Path.refl (centres p k)) h = 1 := by
  refine congrArg ConfigClass.mk (Config.ext fun i t => ?_)
  rcases eq_or_ne i k with rfl | hi
  · exact loopConfig_path_self i _ h t
  · exact loopConfig_path_of_ne _ h hi t

/-- The class of a loop under the map induced by an injective map of the disc. -/
theorem mapHom_loopConfigClass {k : Fin n}
    (φ : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)) (hφ : Injective φ)
    (hpq : ∀ i (z : Metric.closedBall (0 : ℂ) 1), (z : ℂ) = centres p i → (φ z : ℂ) = centres q i)
    {l : Path (centres p k) (centres p k)} (hl : ∀ t, l t ∈ otherFree p k)
    {l' : Path (centres q k) (centres q k)} (hl' : ∀ t, l' t ∈ otherFree q k)
    (h : ∀ t, (φ ⟨l t, (hl t).1⟩ : ℂ) = l' t) :
    ConfigClass.mapHom φ hφ hpq (loopConfigClass k l hl) = loopConfigClass k l' hl' := by
  refine congrArg ConfigClass.mk (Config.ext fun i t => ?_)
  rcases eq_or_ne i k with rfl | hi
  · rw [loopConfig_path_self]
    refine Prod.ext ?_ (congrArg Prod.snd (loopConfig_path_self i l hl t) :)
    rw [← h t]
    exact congrArg (fun z => (φ z : ℂ))
      (Subtype.ext (congrArg Prod.fst (loopConfig_path_self i l hl t)))
  · rw [loopConfig_path_of_ne _ _ hi]
    exact Prod.ext (hpq i _ (congrArg Prod.fst (loopConfig_path_of_ne l hl hi t)))
      (congrArg Prod.snd (loopConfig_path_of_ne l hl hi t) :)

/-- The class of a string link with straight other strings is the class of its moving string. -/
theorem configClassHom_mk_of_isStraight {L : DiscStringLink p} {k : Fin n}
    (hL : ∀ j, j ≠ k → L.IsStraight j) {l : Path (centres p k) (centres p k)}
    (h : ((Config.ofDisc L).horizontal k).HomotopicIn (otherFree p k) l) :
    configClassHom p (HomotopyClass.mk L) = loopConfigClass k l h.mem_right :=
  mk_eq_loopConfigClass (fun j hj t => hL j hj t) h

end LinkHomotopy
