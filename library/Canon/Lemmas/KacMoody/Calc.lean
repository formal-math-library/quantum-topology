/-
Operators of the generating 2-morphisms of the Kac–Moody 2-categories.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCalc

/-!
# Computing in the Kac–Moody 2-categories by operators

For a 2-category presented with the generators `KacMoody.Gen` and a base weight `a`, the
diagrams act on the families of 2-morphisms with source `a`
(`PresentedBicategory.rep`). This file names the operators of the generators standing between
two words: `KacMoody.Zgen a ur γ v` is the operator of the generator `γ μ` with the word
`ur.reverse` on its left and the word `v` on its right, where `μ = v · a` is the weight of the
region on its right. The left word is kept reversed, so that in both words the letters next
to the generator come first. `KacMoody.Zdot`, `KacMoody.Zcross`, `KacMoody.Zunit` and
`KacMoody.Zcounit` are the operators of the dots, crossings, units and counits.

* `KacMoody.Zgen_exch`: the interchange law for two generators side by side.
* `KacMoody.P_Zgen`, `KacMoody.Zgen_P`: an operator of a generator is concentrated at the word
  where it starts and only sees the entries at the word where it ends.
* `KacMoody.rep_whisk_gen`: the operator of a one-layer diagram with words written around it.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- `IsGenFam α regEx domEx codEx γ d c`: the partial family `γ` of generators, one over each
weight at most, consists of generators from the word `d` to the word `c` that live over the
weight indexing them, and these two words have the same target. -/
structure IsGenFam (α : I → X) (regEx : Ex → X) (domEx codEx : Ex → List (Letter I))
    (γ : X → Option (Gen I X Ex)) (d c : List (Letter I)) : Prop where
  /-- The generator indexed by `μ` lives over `μ`. -/
  reg : ∀ μ g, γ μ = some g → Gen.reg regEx g = μ
  /-- The generators start at the word `d`. -/
  dom : ∀ μ g, γ μ = some g → Gen.dom domEx g = d
  /-- The generators end at the word `c`. -/
  cod : ∀ μ g, γ μ = some g → Gen.cod codEx g = c
  /-- The words `d` and `c` have the same target. -/
  target : ∀ μ, wordAct (act α) d μ = wordAct (act α) c μ

/-- The operator, on the families of 2-morphisms with source `a`, of the generator `γ μ`
standing between the words `ur.reverse` and `v`, where `μ = v · a`; it is zero when there is
no generator `γ μ`. -/
noncomputable def Zgen (a : X) (ur : List (Letter I)) (γ : X → Option (Gen I X Ex))
    (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  (γ (wordAct (act α) v a)).elim 0 fun g =>
    layerOp k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a (ur.reverse, g, v)

/-- The projection onto the entries that start at the word `ur.reverse ++ w`. -/
noncomputable def P (a : X) (ur w : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  wordProj k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a (ur.reverse ++ w)

/-- A letter can be moved from the left word of a projection to its right word. -/
theorem P_cons (a : X) (l : Letter I) (ur w : List (Letter I)) :
    (P a (l :: ur) w :
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)) =
      P a ur (l :: w) := by
  rw [P, P, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Projecting twice is projecting once. -/
@[simp]
theorem P_P (a : X) (ur w : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur w (P a ur w f) = P a ur w f :=
  wordProj_wordProj _ _ _

/-- The generator `γ μ` between the words `ur.reverse` and `v` is a layer that is a
diagram. -/
theorem IsGenFam.isLayer {γ : X → Option (Gen I X Ex)} {d c : List (Letter I)}
    (hγ : IsGenFam α regEx domEx codEx γ d c) (a : X) (ur v : List (Letter I))
    {g : Gen I X Ex} (hg : γ (wordAct (act α) v a) = some g) :
    IsLayer (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a (ur.reverse, g, v) := by
  refine ⟨hγ.reg _ _ hg, ?_⟩
  rw [hγ.dom _ _ hg, hγ.cod _ _ hg]
  exact hγ.target _

/-- The operator of a generator is concentrated in the entries at the word where it
starts. -/
theorem P_Zgen {γ : X → Option (Gen I X Ex)} {d c : List (Letter I)}
    (hγ : IsGenFam α regEx domEx codEx γ d c) (a : X) (ur ur' v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ d ++ v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur' w' (Zgen a ur γ v f) = Zgen a ur γ v f := by
  rw [Zgen]
  cases hg : γ (wordAct (act α) v a) with
  | none => simp
  | some g =>
    rw [P, hw, ← hγ.dom _ _ hg]
    exact wordProj_layerOp a (ur.reverse, g, v) f

/-- The operator of a generator only sees the entries at the word where it ends. -/
theorem Zgen_P {γ : X → Option (Gen I X Ex)} {d c : List (Letter I)}
    (hγ : IsGenFam α regEx domEx codEx γ d c) (a : X) (ur ur' v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ c ++ v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zgen a ur γ v (P a ur' w' f) = Zgen a ur γ v f := by
  rw [Zgen]
  cases hg : γ (wordAct (act α) v a) with
  | none => simp
  | some g =>
    rw [P, hw, ← hγ.cod _ _ hg]
    exact layerOp_wordProj a (ur.reverse, g, v) f

/-- The interchange law: a generator of the family `γ` and, on its right behind the word `q`,
a generator of the family `γ'` can be applied in either order. -/
theorem Zgen_exch {γ γ' : X → Option (Gen I X Ex)} {d c d' c' : List (Letter I)}
    (hγ : IsGenFam α regEx domEx codEx γ d c) (hγ' : IsGenFam α regEx domEx codEx γ' d' c')
    (a : X) (ur q r : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zgen a ur γ (q ++ d' ++ r) (Zgen a (q.reverse ++ c.reverse ++ ur) γ' r f) =
      Zgen a (q.reverse ++ d.reverse ++ ur) γ' r (Zgen a ur γ (q ++ c' ++ r) f) := by
  have hreg : wordAct (act α) (q ++ d' ++ r) a = wordAct (act α) (q ++ c' ++ r) a := by
    rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, hγ'.target]
  rw [Zgen, Zgen, Zgen, Zgen, ← hreg]
  cases hg : γ (wordAct (act α) (q ++ d' ++ r) a) with
  | none => simp
  | some g =>
    cases hg' : γ' (wordAct (act α) r a) with
    | none => simp
    | some g' =>
      have hd' := hγ'.dom _ _ hg'
      have hc' := hγ'.cod _ _ hg'
      have hd := hγ.dom _ _ hg
      have hc := hγ.cod _ _ hg
      have h1 : IsLayer (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a
          (ur.reverse, g, q ++ Gen.dom domEx g' ++ r) := by
        rw [hd']
        exact hγ.isLayer a ur _ hg
      have h2 : IsLayer (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a
          (ur.reverse ++ Gen.cod codEx g ++ q, g', r) := by
        have := hγ'.isLayer a (q.reverse ++ c.reverse ++ ur) r hg'
        rw [hc]
        simpa [List.append_assoc] using this
      have key := layerOp_exch (R := R) ur.reverse g q g' r h1 h2 f
      rw [hd', hc', hd, hc] at key
      simpa [List.append_assoc] using key

variable (k α) in
/-- The operator of a one-layer diagram over the weight `v · a` with the words `u` and `v`
written around it. -/
theorem rep_whisk_gen (a lam : X) (u v u' v' : List (Letter I)) (g : X → Gen I X Ex)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
        (whisk k u v (gen k α lam u' g v')) =
      Zgen a (u'.reverse ++ u.reverse) (fun μ => some (g μ)) (v' ++ v) := by
  subst hlam
  rw [gen, whisk_ι, rep_ι, Zgen, wordAct_append]
  simp

/-- If an operator `A` passes through `B` and becomes `A'`, so do its powers. -/
theorem pow_apply_comm_left {M : Type*} [AddCommMonoid M] [Module k M] {A A' B : Module.End k M}
    (h : ∀ f, A (B f) = B (A' f)) (n : ℕ) (f : M) : (A ^ n) (B f) = B ((A' ^ n) f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- If an operator `B` passes through `A` and becomes `B'`, so do its powers. -/
theorem pow_apply_comm_right {M : Type*} [AddCommMonoid M] [Module k M]
    {A B B' : Module.End k M} (h : ∀ f, A (B f) = B' (A f)) (n : ℕ) (f : M) :
    A ((B ^ n) f) = (B' ^ n) (A f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

/-- The operator of the dot on a strand `E_i` between the words `ur.reverse` and `v`. -/
noncomputable def Zdot (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  Zgen a ur (fun μ => some (Gen.dot i μ)) v

/-- The operator of the crossing `τ_ij` on strands `E_i E_j` between the words `ur.reverse`
and `v`. -/
noncomputable def Zcross (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  Zgen a ur (fun μ => some (Gen.cross i j μ)) v

/-- The operator of the unit `η_i`, creating `F_i E_i` between the words `ur.reverse` and
`v`. -/
noncomputable def Zunit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  Zgen a ur (fun μ => some (Gen.unit i μ)) v

/-- The operator of the counit `ε_i`, removing `E_i F_i` between the words `ur.reverse` and
`v`. -/
noncomputable def Zcounit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  Zgen a ur (fun μ => some (Gen.counit i μ)) v

/-- The operator of the family of the dots is `Zdot`. -/
theorem Zgen_dot (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    (Zgen a ur (fun μ => some (Gen.dot i μ)) v :
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)) =
      Zdot a ur i v :=
  rfl

/-- The operator of the family of the crossings is `Zcross`. -/
theorem Zgen_cross (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I)) :
    (Zgen a ur (fun μ => some (Gen.cross i j μ)) v :
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)) =
      Zcross a ur i j v :=
  rfl

/-- The operator of the family of the units is `Zunit`. -/
theorem Zgen_unit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    (Zgen a ur (fun μ => some (Gen.unit i μ)) v :
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)) =
      Zunit a ur i v :=
  rfl

/-- The operator of the family of the counits is `Zcounit`. -/
theorem Zgen_counit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    (Zgen a ur (fun μ => some (Gen.counit i μ)) v :
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)) =
      Zcounit a ur i v :=
  rfl

/-- The dots form a family of generators from `E_i` to `E_i`. -/
theorem isGenFam_dot (i : I) :
    IsGenFam α regEx domEx codEx (fun μ => some (Gen.dot i μ)) [(1, i)] [(1, i)] :=
  ⟨fun μ g hg => by cases hg; rfl, fun μ g hg => by cases hg; rfl,
    fun μ g hg => by cases hg; rfl, fun μ => rfl⟩

/-- The crossings form a family of generators from `E_i E_j` to `E_j E_i`. -/
theorem isGenFam_cross (i j : I) :
    IsGenFam α regEx domEx codEx (fun μ => some (Gen.cross i j μ)) [(1, i), (1, j)]
      [(1, j), (1, i)] :=
  ⟨fun μ g hg => by cases hg; rfl, fun μ g hg => by cases hg; rfl,
    fun μ g hg => by cases hg; rfl, fun μ => by simp [wordAct, add_right_comm]⟩

/-- The units form a family of generators from the empty word to `F_i E_i`. -/
theorem isGenFam_unit (i : I) :
    IsGenFam α regEx domEx codEx (fun μ => some (Gen.unit i μ)) [] [(-1, i), (1, i)] :=
  ⟨fun μ g hg => by cases hg; rfl, fun μ g hg => by cases hg; rfl,
    fun μ g hg => by cases hg; rfl, fun μ => by simp [wordAct]⟩

/-- The counits form a family of generators from `E_i F_i` to the empty word. -/
theorem isGenFam_counit (i : I) :
    IsGenFam α regEx domEx codEx (fun μ => some (Gen.counit i μ)) [(1, i), (-1, i)] [] :=
  ⟨fun μ g hg => by cases hg; rfl, fun μ g hg => by cases hg; rfl,
    fun μ g hg => by cases hg; rfl, fun μ => by simp [wordAct]⟩

/-- The operator of the dot is concentrated in the entries at the word where it starts. -/
theorem P_Zdot (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur' w' (Zdot a ur i v f) = Zdot a ur i v f :=
  P_Zgen (isGenFam_dot i) a ur ur' v w' (by simpa using hw) f

/-- The operator of the dot only sees the entries at the word where it ends. -/
theorem Zdot_P (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i v (P a ur' w' f) = Zdot a ur i v f :=
  Zgen_P (isGenFam_dot i) a ur ur' v w' (by simpa using hw) f

/-- The operator of a crossing is concentrated in the entries at the word where it starts. -/
theorem P_Zcross (a : X) (ur ur' : List (Letter I)) (i j : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: (1, j) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur' w' (Zcross a ur i j v f) = Zcross a ur i j v f :=
  P_Zgen (isGenFam_cross i j) a ur ur' v w' (by simpa using hw) f

/-- The operator of a crossing only sees the entries at the word where it ends. -/
theorem Zcross_P (a : X) (ur ur' : List (Letter I)) (i j : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, j) :: (1, i) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j v (P a ur' w' f) = Zcross a ur i j v f :=
  Zgen_P (isGenFam_cross i j) a ur ur' v w' (by simpa using hw) f

/-- The operator of a unit is concentrated in the entries at the word where it starts. -/
theorem P_Zunit (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur' w' (Zunit a ur i v f) = Zunit a ur i v f :=
  P_Zgen (isGenFam_unit i) a ur ur' v w' (by simpa using hw) f

/-- The operator of a unit only sees the entries at the word where it ends. -/
theorem Zunit_P (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, i) :: (1, i) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i v (P a ur' w' f) = Zunit a ur i v f :=
  Zgen_P (isGenFam_unit i) a ur ur' v w' (by simpa using hw) f

/-- The operator of a counit is concentrated in the entries at the word where it starts. -/
theorem P_Zcounit (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: (-1, i) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur' w' (Zcounit a ur i v f) = Zcounit a ur i v f :=
  P_Zgen (isGenFam_counit i) a ur ur' v w' (by simpa using hw) f

/-- The operator of a counit only sees the entries at the word where it ends. -/
theorem Zcounit_P (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i v (P a ur' w' f) = Zcounit a ur i v f :=
  Zgen_P (isGenFam_counit i) a ur ur' v w' (by simpa using hw) f

/-- A power of a dot commutes with the projection onto the entries at its word. -/
theorem P_Zdot_pow (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: v) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur' w' ((Zdot a ur i v ^ n) f) = (Zdot a ur i v ^ n) (P a ur' w' f) :=
  pow_apply_comm_right (fun g => by rw [P_Zdot a ur ur' i v w' hw, Zdot_P a ur ur' i v w' hw]) n f

end KacMoody
