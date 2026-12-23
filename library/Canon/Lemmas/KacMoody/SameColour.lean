/-
The decomposition of `E_i F_i 1_λ` and `F_i E_i 1_λ` in the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.DividedPower.Idempotent
import Canon.KacMoody.Grading
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.Bicategory.PresentedGraded
import Canon.Lemmas.Bicategory.Retract
import Canon.Lemmas.KacMoody.HalfDecategorificationThree

/-!
# `E_i` and `F_i` of the same colour in the 2-category of Khovanov and Lauda

In the 2-category `KacMoody.U`, at a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0` the 1-morphism
`E_i F_i 1_λ` is the direct sum of `F_i E_i 1_λ` and of `d` copies of `1_λ`, with the grading
shifts `d_i (d - 1 - 2 t)` for `t < d`; at a weight with `⟨h_i, λ⟩ = -d ≤ 0` the 1-morphism
`F_i E_i 1_λ` is the direct sum of `E_i F_i 1_λ` and of the same shifts of `1_λ`.

* `KacMoody.U.exists_retracts_E_F`, `KacMoody.U.exists_retracts_F_E`: the 2-morphisms that
  split the summands off. The copy `t` of `1_λ` is cut out by `t` dots and a cap, and by the sum
  over `f < d - t` of a fake bubble of degree `f`, a cup and `d - 1 - t - f` dots. Their sum
  with the two sideways crossings is the identity by the relation of `KacMoody.extendedRel` on
  `E_i F_i 1_λ` (on `F_i E_i 1_λ`), and they are orthogonal by the recursion that defines the
  fake bubbles (`KacMoody.ccwBubble_eq_neg_smul_sum`, `KacMoody.cwBubble_eq_neg_smul_sum`,
  `KacMoody.sum_comp_eq_ite_of_invSeries`).
* `CategoryTheory.Bicategory.SplitGrothendieck.classOf_eq_add_sum_of_retracts`,
  `CategoryTheory.Bicategory.SplitGrothendieck.nonempty_iso_biprod_biproduct_of_retracts`: such
  2-morphisms give the relation `[f] = [g] + ∑ t, [u{s t}]` in the split Grothendieck category
  of the shifted 1-morphisms, and an isomorphism of `f` with the direct sum of `g` and the
  `u{s t}` in the category of shifted 1-morphisms completed by formal finite direct sums and
  images of idempotents.
-/

open CategoryTheory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  {a b : PresentedBicategory k act reg dom cod R}

/-- The class of a finite sum of spans of diagrams is the sum of the classes. -/
theorem cell_sum {ι : Type*} (s : Finset ι) {f g : a ⟶ b} (p : ι → PreCell k L G)
    (hp : ∀ i, p i ∈ cells k act reg dom cod a.as f.1 g.1) :
    cell f g (∑ i ∈ s, p i) (Submodule.sum_mem _ fun i _ => hp i) =
      ∑ i ∈ s, cell f g (p i) (hp i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert (f := fun i => cell f g (p i) (hp i)) hi, ← ih, ← cell_add]
    exact cell_congr (Finset.sum_insert hi)

/-- The class of a scalar of the free algebra is the scalar multiple of the identity. -/
theorem cell_algebraMap (f : a ⟶ b) (r : k)
    (hr : algebraMap k (PreCell k L G) r ∈ cells k act reg dom cod a.as f.1 f.1) :
    cell f f (algebraMap k (PreCell k L G) r) hr = r • 𝟙 f := by
  rw [id_eq_cell, ← cell_smul]
  exact cell_congr (Algebra.algebraMap_eq_smul_one r)

end PresentedBicategory

namespace CategoryTheory.Bicategory

open Idempotents Limits

section Family

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] {a b : B}

/-- If 2-morphisms `η i : f ⟶ g i` and `θ i : g i ⟶ f`, for `i` in a finite type, satisfy
`θ i ≫ η i = 𝟙` and `θ i ≫ η j = 0` for `i ≠ j`, then the sum of the `η i ≫ θ i` is an
idempotent of `f` whose image, in the category of 1-morphisms completed by formal finite direct
sums and images of idempotents, is the direct sum of the `g i`. -/
theorem nonempty_karOfIdem_sum_iso_biproduct {f : a ⟶ b} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → (a ⟶ b)) (η : ∀ i, f ⟶ g i) (θ : ∀ i, g i ⟶ f) (h₁ : ∀ i, θ i ≫ η i = 𝟙 (g i))
    (h₀ : ∀ i j, i ≠ j → θ i ≫ η j = 0)
    (he : (∑ i, η i ≫ θ i) ≫ ∑ i, η i ≫ θ i = ∑ i, η i ≫ θ i) :
    Nonempty (karOfIdem f (∑ i, η i ≫ θ i) he ≅
      ⨁ fun i => karOfIdem (g i) (𝟙 (g i)) (Category.id_comp _)) := by
  have heη : ∀ i, (∑ j, η j ≫ θ j) ≫ η i = η i := fun i => by
    rw [Preadditive.sum_comp, Finset.sum_eq_single i (fun j _ hj => by
      rw [Category.assoc, h₀ j i hj, comp_zero]) (fun h => absurd (Finset.mem_univ i) h),
      Category.assoc, h₁, Category.comp_id]
  have hθe : ∀ i, θ i ≫ ∑ j, η j ≫ θ j = θ i := fun i => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ hj => by
      rw [← Category.assoc, h₀ i j (Ne.symm hj), zero_comp])
      (fun h => absurd (Finset.mem_univ i) h), ← Category.assoc, h₁, Category.id_comp]
  have hsum : ∀ s : Finset ι, matOfMap (∑ i ∈ s, η i ≫ θ i) =
      ∑ i ∈ s, matOfMap (η i ≫ θ i) := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, matOfMap_add, ih]
  let c : Bicone fun i => karOfIdem (g i) (𝟙 (g i)) (Category.id_comp _) :=
    { pt := karOfIdem f (∑ i, η i ≫ θ i) he
      π := fun i => ⟨matOfMap (η i), by
        show matOfMap (∑ j, η j ≫ θ j) ≫ matOfMap (η i) ≫ matOfMap (𝟙 (g i)) = matOfMap (η i)
        rw [matOfMap_comp, matOfMap_comp, Category.comp_id, heη]⟩
      ι := fun i => ⟨matOfMap (θ i), by
        show matOfMap (𝟙 (g i)) ≫ matOfMap (θ i) ≫ matOfMap (∑ j, η j ≫ θ j) = matOfMap (θ i)
        rw [matOfMap_comp, matOfMap_comp, hθe, Category.id_comp]⟩
      ι_π := fun i j => by
        by_cases hij : i = j
        · subst hij
          rw [dif_pos rfl, eqToHom_refl]
          refine Karoubi.hom_ext _ _ ?_
          show matOfMap (θ i) ≫ matOfMap (η i) = matOfMap (𝟙 (g i))
          rw [matOfMap_comp, h₁]
        · rw [dif_neg hij]
          refine Karoubi.hom_ext _ _ ?_
          show matOfMap (θ i) ≫ matOfMap (η j) = 0
          rw [matOfMap_comp, h₀ i j hij]
          rfl }
  have hc : c.IsBilimit := isBilimitOfTotal c (Karoubi.hom_ext _ _ (by
    rw [Karoubi.sum_hom]
    show ∑ i, matOfMap (η i) ≫ matOfMap (θ i) = matOfMap (∑ i, η i ≫ θ i)
    simp only [matOfMap_comp]
    exact (hsum Finset.univ).symm))
  exact ⟨biproduct.uniqueUpToIso _ hc⟩

end Family

namespace SplitGrothendieck

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- If 2-morphisms `σ : f ⟶ g`, `ψ : g ⟶ f` of degree zero and `p t : f ⟶ u` of degrees `-r t`,
`q t : u ⟶ f` of degrees `r t`, for `t` in a finite type, satisfy
`σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f`, `ψ ≫ σ = 𝟙 g`, `q t ≫ p t = 𝟙 u` and `q t ≫ p s = 0` for
`t ≠ s`, then `f` is the sum of `g` and of the shifts of `u` by the `r t`:
`[f] = [g] + ∑ t, [u{r t}]` in the split Grothendieck category of the shifted 1-morphisms. -/
theorem classOf_eq_add_sum_of_retracts {a b : B} (f g u : a ⟶ b) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (r : ι → ℤ) (σ : f ⟶ g) (ψ : g ⟶ f) (p : ι → (f ⟶ u)) (q : ι → (u ⟶ f))
    (hσ : σ ∈ Grading.deg f g 0) (hψ : ψ ∈ Grading.deg g f 0)
    (hp : ∀ t, p t ∈ Grading.deg f u (-r t)) (hq : ∀ t, q t ∈ Grading.deg u f (r t))
    (h1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0) :
    classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk f 0) =
      classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk g 0) +
        ∑ t, classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk u (r t)) := by
  have he : ∀ t, (p t ≫ q t) ≫ p t ≫ q t = p t ≫ q t := fun t => by
    rw [Category.assoc, ← Category.assoc (q t), h3 t t, if_pos rfl, Category.id_comp]
  have hd : ∀ t, p t ≫ q t ∈ Grading.deg f f 0 := fun t =>
    Grading.mem_of_eq (neg_add_cancel (r t)) (Grading.comp_mem (hp t) (hq t))
  have horth : ∀ t s, t ≠ s → (p t ≫ q t) ≫ p s ≫ q s = 0 := fun t s hts => by
    rw [Category.assoc, ← Category.assoc (q t), h3 t s, if_neg hts, Limits.zero_comp,
      Limits.comp_zero]
  have hS : (∑ t, p t ≫ q t) ≫ ∑ t, p t ≫ q t = ∑ t, p t ≫ q t := by
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single t (fun s _ hs => horth t s (Ne.symm hs))
      (fun h => absurd (Finset.mem_univ t) h), he]
  have hSd : ∑ t, p t ≫ q t ∈ Grading.deg f f 0 := AddSubgroup.sum_mem _ fun t _ => hd t
  have he1 : (σ ≫ ψ) ≫ σ ≫ ψ = σ ≫ ψ := by
    rw [Category.assoc, ← Category.assoc ψ, h2, Category.id_comp]
  have hd1 : σ ≫ ψ ∈ Grading.deg f f 0 :=
    Grading.mem_of_eq (add_zero 0) (Grading.comp_mem hσ hψ)
  have e2 : ∑ t, p t ≫ q t = 𝟙 f - σ ≫ ψ := by rw [← h1]; abel
  have h12 : (σ ≫ ψ) ≫ ∑ t, p t ≫ q t = 0 := by
    rw [e2, Preadditive.comp_sub, Category.comp_id, he1, sub_self]
  have h21 : (∑ t, p t ≫ q t) ≫ σ ≫ ψ = 0 := by
    rw [e2, Preadditive.sub_comp, Category.id_comp, he1, sub_self]
  have s1 : classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
      (Shifted.Hom.mk f 0) =
      classOfShiftedIdem f 0 (σ ≫ ψ) he1 hd1 +
        classOfShiftedIdem f 0 (∑ t, p t ≫ q t) hS hSd := by
    rw [← classOfShiftedIdem_add f 0 (σ ≫ ψ) (∑ t, p t ≫ q t) he1 hd1 hS hSd h12 h21
      (by rw [h1, Category.id_comp]) (by rw [h1]; exact Grading.id_mem f)]
    exact classOfShiftedIdem_congr f rfl h1.symm (Category.id_comp _) (Grading.id_mem f) _ _
  have s2 : classOfShiftedIdem f 0 (σ ≫ ψ) he1 hd1 =
      classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk g 0) :=
    classOfIdem_eq_of_factor _ _
      (⟨σ, Grading.mem_of_eq (sub_self 0).symm hσ⟩ :
        (Shifted.Hom.mk f 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶ Shifted.Hom.mk g 0)
      (⟨ψ, Grading.mem_of_eq (sub_self 0).symm hψ⟩ :
        (Shifted.Hom.mk g 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶ Shifted.Hom.mk f 0)
      rfl (Subtype.ext h2)
  have s3 : classOfShiftedIdem f 0 (∑ t, p t ≫ q t) hS hSd =
      ∑ t, classOfShiftedIdem f 0 (p t ≫ q t) (he t) (hd t) :=
    KacMoody.classOfShiftedIdem_sum f 0 (fun t => p t ≫ q t) he hd horth Finset.univ hS hSd
  have s4 : ∀ t, classOfShiftedIdem f 0 (p t ≫ q t) (he t) (hd t) =
      classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk u (r t)) := fun t =>
    classOfIdem_eq_of_factor _ _
      (⟨p t, Grading.mem_of_eq (by ring) (hp t)⟩ :
        (Shifted.Hom.mk f 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
          Shifted.Hom.mk u (r t))
      (⟨q t, Grading.mem_of_eq (by ring) (hq t)⟩ :
        (Shifted.Hom.mk u (r t) : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
          Shifted.Hom.mk f 0)
      rfl (Subtype.ext ((h3 t t).trans (if_pos rfl)))
  rw [s1, s2, s3]
  exact congrArg _ (Finset.sum_congr rfl fun t _ => s4 t)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- If 2-morphisms `σ : f ⟶ g`, `ψ : g ⟶ f` of degree zero and `p t : f ⟶ u` of degrees `-r t`,
`q t : u ⟶ f` of degrees `r t`, for `t` in a finite type, satisfy
`σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f`, `ψ ≫ σ = 𝟙 g`, `q t ≫ p t = 𝟙 u` and `q t ≫ p s = 0` for
`t ≠ s`, then, in the category of shifted 1-morphisms completed by formal finite direct sums and
images of idempotents, `f` is isomorphic to the direct sum of `g` and of the shifts of `u` by
the `r t`. -/
theorem nonempty_iso_biprod_biproduct_of_retracts {a b : B} (f g u : a ⟶ b) {ι : Type}
    [Fintype ι] [DecidableEq ι] (r : ι → ℤ) (σ : f ⟶ g) (ψ : g ⟶ f) (p : ι → (f ⟶ u))
    (q : ι → (u ⟶ f)) (hσ : σ ∈ Grading.deg f g 0) (hψ : ψ ∈ Grading.deg g f 0)
    (hp : ∀ t, p t ∈ Grading.deg f u (-r t)) (hq : ∀ t, q t ∈ Grading.deg u f (r t))
    (h1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0) :
    Nonempty (karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f 0) (𝟙 _) (Category.id_comp _) ≅
      karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk g 0)
          (𝟙 _) (Category.id_comp _) ⊞
        ⨁ fun t => karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk u (r t)) (𝟙 _) (Category.id_comp _)) := by
  let F : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b := Shifted.Hom.mk f 0
  let G : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b := Shifted.Hom.mk g 0
  let U : ι → ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) := fun t => Shifted.Hom.mk u (r t)
  let S : F ⟶ G := ⟨σ, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hσ⟩
  let T : G ⟶ F := ⟨ψ, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hψ⟩
  let P : ∀ t, F ⟶ U t := fun t => ⟨p t, Grading.mem_of_eq (by ring) (hp t)⟩
  let Q : ∀ t, U t ⟶ F := fun t => ⟨q t, Grading.mem_of_eq (by ring) (hq t)⟩
  have H1 : S ≫ T + ∑ t, P t ≫ Q t = 𝟙 F := by
    refine Subtype.ext ?_
    refine (congrArg (fun x => σ ≫ ψ + x) (AddSubgroup.val_finsetSum _ _ _)).trans ?_
    exact h1
  have H2 : T ≫ S = 𝟙 G := Subtype.ext h2
  have H3 : ∀ t, Q t ≫ P t = 𝟙 (U t) := fun t => Subtype.ext ((h3 t t).trans (if_pos rfl))
  have H0 : ∀ t s, t ≠ s → Q t ≫ P s = 0 := fun t s hts =>
    Subtype.ext ((h3 t s).trans (if_neg hts))
  have he1 : (S ≫ T) ≫ S ≫ T = S ≫ T := by
    rw [Category.assoc, ← Category.assoc T, H2, Category.id_comp]
  have e2 : ∑ t, P t ≫ Q t = 𝟙 F - S ≫ T := by rw [← H1]; abel
  have he2 : (∑ t, P t ≫ Q t) ≫ ∑ t, P t ≫ Q t = ∑ t, P t ≫ Q t := by
    rw [e2, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, he1]
    abel
  have h12 : (S ≫ T) ≫ ∑ t, P t ≫ Q t = 0 := by
    rw [e2, Preadditive.comp_sub, Category.comp_id, he1, sub_self]
  have h21 : (∑ t, P t ≫ Q t) ≫ S ≫ T = 0 := by
    rw [e2, Preadditive.sub_comp, Category.id_comp, he1, sub_self]
  have i₁ : karOfIdem F (𝟙 F) (Category.id_comp _) ≅
      karOfIdem F (S ≫ T) he1 ⊞ karOfIdem F (∑ t, P t ≫ Q t) he2 :=
    karOfIdemAddIso F (Category.id_comp _) he1 he2 h12 h21 H1
  have i₂ : karOfIdem F (S ≫ T) he1 ≅ karOfIdem G (𝟙 G) (Category.id_comp _) :=
    karOfIdemIso he1 (Category.id_comp _) S T rfl H2
  obtain ⟨i₃⟩ := nonempty_karOfIdem_sum_iso_biproduct U P Q H3 H0 he2
  exact ⟨i₁ ≪≫ biprod.mapIso i₂ i₃⟩

end SplitGrothendieck

end CategoryTheory.Bicategory

namespace KacMoody

section Series

variable (k : Type*) [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The coefficients of `KacMoody.invSeries` do not depend on the order of truncation. -/
theorem invSeries_of_lt (c : k) (q : ℕ → B) {n a : ℕ} (ha : a < n) :
    invSeries k c q n a = invSeries k c q (a + 1) a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
    · rw [invSeries_succ, Function.update_of_ne (Nat.ne_of_lt h), ih h]
    · rfl

/-- The constant coefficient of `KacMoody.invSeries`. -/
theorem invSeries_one_zero (c : k) (q : ℕ → B) : invSeries k c q 1 0 = algebraMap k B c := by
  simp [invSeries]

/-- The recursion for the coefficients of `KacMoody.invSeries`. -/
theorem invSeries_succ_self (c : k) (q : ℕ → B) {j : ℕ} (hj : j ≠ 0) :
    invSeries k c q (j + 1) j =
      -(c • ∑ a ∈ Finset.range j, invSeries k c q (a + 1) a * q (j - a)) := by
  rw [invSeries_succ, Function.update_self, if_neg hj]
  refine congrArg (fun x => -(c • x)) (Finset.sum_congr rfl fun a ha => ?_)
  rw [invSeries_of_lt k c q (Finset.mem_range.1 ha)]

end Series

section Convolution

variable {C : Type*} [Category C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C]

/-- Let `P` and `β` be sequences of endomorphisms of an object `u` of a `k`-linear category,
`d` a number and `c`, `c'` scalars with `c c' = 1` such that `β m = 0` for `m < d - 1`,
`β (d - 1) = c`, `P 0 = c'` and `P j = -c' ∑_{a < j} P a ≫ β (d - 1 + j - a)` for `0 < j < d`.
Then, for `t, s < d`, the sum of the `P f ≫ β (d - 1 - t - f + s)` over `f < d - t` is the
identity when `t = s` and zero otherwise. -/
theorem sum_comp_eq_ite_of_invSeries {u : C} (P β : ℕ → (u ⟶ u)) (d : ℕ) (c c' : k)
    (hcc' : c * c' = 1) (hβ0 : ∀ m, m + 1 < d → β m = 0) (hβ1 : 0 < d → β (d - 1) = c • 𝟙 u)
    (hP0 : P 0 = c' • 𝟙 u)
    (hP : ∀ j, 1 ≤ j → j < d →
      P j = -(c' • ∑ a ∈ Finset.range j, P a ≫ β (d - 1 + (j - a))))
    {t s : ℕ} (ht : t < d) (hs : s < d) :
    ∑ f ∈ Finset.range (d - t), P f ≫ β (d - 1 - t - f + s) = if t = s then 𝟙 u else 0 := by
  rcases Nat.lt_trichotomy s t with hst | rfl | hst
  · rw [if_neg (Nat.ne_of_gt hst)]
    refine Finset.sum_eq_zero fun f hf => ?_
    have hf' : f < d - t := Finset.mem_range.1 hf
    rw [hβ0 _ (by omega), Limits.comp_zero]
  · rw [if_pos rfl, Finset.sum_eq_single 0]
    · have h1 : d - 1 - s - 0 + s = d - 1 := by omega
      rw [h1, hP0, hβ1 (by omega), Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        smul_smul, mul_comm, hcc', one_smul]
    · intro f hf hf0
      have hf' : f < d - s := Finset.mem_range.1 hf
      rw [hβ0 _ (by omega), Limits.comp_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [if_neg (Nat.ne_of_lt hst)]
    have hsub : Finset.range (s - t + 1) ⊆ Finset.range (d - t) :=
      Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset hsub (fun f hf hf' => by
      have h1 : f < d - t := Finset.mem_range.1 hf
      have h2 : ¬ f < s - t + 1 := fun h => hf' (Finset.mem_range.2 h)
      rw [hβ0 _ (by omega), Limits.comp_zero]), Finset.sum_range_succ]
    have h3 : d - 1 - t - (s - t) + s = d - 1 := by omega
    have h4 : ∑ f ∈ Finset.range (s - t), P f ≫ β (d - 1 - t - f + s) =
        ∑ a ∈ Finset.range (s - t), P a ≫ β (d - 1 + (s - t - a)) :=
      Finset.sum_congr rfl fun f hf => by
        have h1 : f < s - t := Finset.mem_range.1 hf
        have h5 : d - 1 - t - f + s = d - 1 + (s - t - f) := by omega
        rw [h5]
    rw [h3, h4, hβ1 (by omega), Linear.comp_smul, Category.comp_id]
    conv_lhs => rw [hP (s - t) (by omega) (by omega)]
    rw [smul_neg, smul_smul, hcc', one_smul, add_neg_cancel]

end Convolution


universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (c : X → I → kˣ)

/-- In a region `λ` with `⟨h_i, λ⟩ ≥ 0` the counterclockwise bubble of degree zero is the fake
bubble `(c λ i)⁻¹`. -/
theorem ccwBubble_zero_of_nonneg (lam : X) (i : I) (hd : 0 ≤ h i lam) :
    ccwBubble k α h c lam i 0 = algebraMap k _ (((c lam i)⁻¹ : kˣ) : k) := by
  rw [ccwBubble, if_neg (by omega), invSeries_one_zero]

/-- In a region `λ` with `⟨h_i, λ⟩ = d ≥ 0` the counterclockwise bubbles of degrees `j` with
`0 < j ≤ d` are fake: they are given by the recursion that inverts the series of the clockwise
bubbles. -/
theorem ccwBubble_eq_neg_smul_sum (lam : X) (i : I) (d : ℕ) (hd : h i lam = d) {j : ℕ}
    (hj0 : j ≠ 0) (hjd : j ≤ d) :
    ccwBubble k α h c lam i j = -((((c lam i)⁻¹ : kˣ) : k) •
      ∑ a ∈ Finset.range j, ccwBubble k α h c lam i a * bubbleCW k α lam i (d - 1 + (j - a))) := by
  rw [ccwBubble, if_neg (by omega), invSeries_succ_self k _ _ hj0]
  refine congrArg (fun x => -((((c lam i)⁻¹ : kˣ) : k) • x)) (Finset.sum_congr rfl fun a ha => ?_)
  have ha' : a < j := Finset.mem_range.1 ha
  have h1 : (h i lam - 1 + ((j - a : ℕ) : ℤ)).toNat = d - 1 + (j - a) := by omega
  rw [ccwBubble, if_neg (by omega)]
  show _ * bubbleCW k α lam i (h i lam - 1 + ((j - a : ℕ) : ℤ)).toNat = _
  rw [h1]

/-- In a region `λ` with `⟨h_i, λ⟩ ≤ 0` the clockwise bubble of degree zero is the fake bubble
`c λ i`. -/
theorem cwBubble_zero_of_nonpos (lam : X) (i : I) (hd : h i lam ≤ 0) :
    cwBubble k α h c lam i 0 = algebraMap k _ (c lam i : k) := by
  rw [cwBubble, if_neg (by omega), invSeries_one_zero]

/-- In a region `λ` with `⟨h_i, λ⟩ = -d ≤ 0` the clockwise bubbles of degrees `j` with
`0 < j ≤ d` are fake: they are given by the recursion that inverts the series of the
counterclockwise bubbles. -/
theorem cwBubble_eq_neg_smul_sum (lam : X) (i : I) (d : ℕ) (hd : h i lam = -d) {j : ℕ}
    (hj0 : j ≠ 0) (hjd : j ≤ d) :
    cwBubble k α h c lam i j = -((c lam i : k) •
      ∑ a ∈ Finset.range j, cwBubble k α h c lam i a * bubbleCCW k α lam i (d - 1 + (j - a))) := by
  rw [cwBubble, if_neg (by omega), invSeries_succ_self k _ _ hj0]
  refine congrArg (fun x => -((c lam i : k) • x)) (Finset.sum_congr rfl fun a ha => ?_)
  have ha' : a < j := Finset.mem_range.1 ha
  have h1 : (-h i lam - 1 + ((j - a : ℕ) : ℤ)).toNat = d - 1 + (j - a) := by omega
  rw [cwBubble, if_neg (by omega)]
  show _ * bubbleCCW k α lam i (-h i lam - 1 + ((j - a : ℕ) : ℤ)).toNat = _
  rw [h1]


section Retracts

open CategoryTheory.Bicategory PresentedBicategory

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0`, the 1-morphism `E_i F_i 1_λ` splits into
`F_i E_i 1_λ` and `d` copies of `1_λ`. There are 2-morphisms `σ` (the sideways crossing) from
`E_i F_i 1_λ` to `F_i E_i 1_λ` and `ψ` (minus the other sideways crossing) back, of degree
zero, and for `t < d` 2-morphisms `p t` (`t` dots and a cap) from `E_i F_i 1_λ` to `1_λ` of
degree `-d_i (d - 1 - 2 t)` and `q t` (the sum over `f < d - t` of a fake bubble of degree `f`,
a cup and `d - 1 - t - f` dots) back, of the opposite degree, such that
`σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙`, `ψ ≫ σ = 𝟙`, `q t ≫ p t = 𝟙` and `q t ≫ p s = 0` for `t ≠ s`. -/
theorem U.exists_retracts_E_F (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (σ : U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1 ⟶
        U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2)
      (ψ : U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2 ⟶
        U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1)
      (p : Fin d → (U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1 ⟶
        U.word k α h Q c [] lam lam h0))
      (q : Fin d → (U.word k α h Q c [] lam lam h0 ⟶
        U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1)),
      σ ∈ Grading.deg _ _ 0 ∧ ψ ∈ Grading.deg _ _ 0 ∧
      (∀ t : Fin d, p t ∈ Grading.deg _ _ (-((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))))) ∧
      (∀ t : Fin d, q t ∈ Grading.deg _ _ ((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ)))) ∧
      σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 _ ∧ ψ ≫ σ = 𝟙 _ ∧
      ∀ t s, q t ≫ p s = if t = s then 𝟙 _ else 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  set f := U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1 with hf
  set g := U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2 with hg
  set u := U.word k α h Q c [] lam lam h0 with hu
  -- the diagrams
  let x : PreCell k (Letter I) (Gen I X (LeftGen I X)) := gen k α lam [] (Gen.dot i) [(-1, i)]
  let ε : PreCell k (Letter I) (Gen I X (LeftGen I X)) := gen k α lam [] (Gen.counit i) []
  let η : PreCell k (Letter I) (Gen I X (LeftGen I X)) := gen k α lam [] (Gen.lunit i) []
  have hx : x ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord [(1, i, 1), (-1, i, 1)]) (plainWord [(1, i, 1), (-1, i, 1)]) := by
    have h := gen_dot_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam [] i [(-1, i)]
    simpa [plainWord] using h
  have hε : ε ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord [(1, i, 1), (-1, i, 1)]) (plainWord []) := by
    have h := gen_counit_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam [] i []
    simpa [plainWord] using h
  have hη : η ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord []) (plainWord [(1, i, 1), (-1, i, 1)]) := by
    have h := gen_lunit_mem_cells (k := k) (α := α) lam [] i []
    simpa [plainWord] using h
  have hσ : sigma k α lam i i ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord [(1, i, 1), (-1, i, 1)])
        (plainWord [(-1, i, 1), (1, i, 1)]) := by
    have h := sigma_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam i i
    simpa [plainWord] using h
  have hσ' : sigma' k α lam i i ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord [(-1, i, 1), (1, i, 1)])
        (plainWord [(1, i, 1), (-1, i, 1)]) := by
    have h := sigma'_mem_cells (k := k) (α := α) lam i i
    simpa [plainWord] using h
  have hcc : ∀ j, ccwBubble k α h c lam i j ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord []) (plainWord []) := fun j => by
    have h := ccwBubble_mem_cells (k := k) (α := α) h c lam i j
    simpa [plainWord] using h
  have hcw : ∀ m, bubbleCW k α lam i m ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord []) (plainWord []) := fun m => by
    have h := bubbleCW_mem_cells (k := k) (α := α) lam i m
    simpa [plainWord] using h
  have hp : ∀ t : ℕ, x ^ t * ε ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord [(1, i, 1), (-1, i, 1)]) (plainWord []) :=
    fun t => mul_mem_cells (pow_mem_cells hx t) hε
  have hq : ∀ t : ℕ, ∑ f₂ ∈ Finset.range (d - t),
      ccwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord [])
        (plainWord [(1, i, 1), (-1, i, 1)]) :=
    fun t => Submodule.sum_mem _ fun f₂ _ =>
      mul_mem_cells (mul_mem_cells (hcc f₂) hη) (pow_mem_cells hx _)
  have hr : ∀ r : k, algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X))) r ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord [])
        (plainWord []) := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_cells _ _)
  -- the bubbles, as endomorphisms of the identity 1-morphism
  let P : ℕ → (u ⟶ u) := fun j => cell u u (ccwBubble k α h c lam i j) (hcc j)
  let β : ℕ → (u ⟶ u) := fun m => cell u u (bubbleCW k α lam i m) (hcw m)
  have hβ0 : ∀ m, m + 1 < d → β m = 0 := fun m hm => by
    have hmem : bubbleCW k α lam i m ∈ extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩))))
    exact cell_eq_zero_iff.2 (mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem))
  have hβ1 : 0 < d → β (d - 1) = (c lam i : k) • 𝟙 u := fun hd0 => by
    have hm1 : ((d - 1 : ℕ) : ℤ) = h i lam - 1 := by omega
    have hmem : bubbleCW k α lam i (d - 1) - algebraMap k _ (c lam i : k) ∈
        extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, d - 1, hm1, rfl, rfl, rfl⟩)))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    have h4 : cell u u (bubbleCW k α lam i (d - 1)) (hcw (d - 1)) =
        cell u u (algebraMap k _ (c lam i : k)) (hr _) := cell_eq_cell_iff.2 h3
    have h5 : cell u u (algebraMap k _ (c lam i : k)) (hr _) = (c lam i : k) • 𝟙 u :=
      cell_algebraMap u _ (hr _)
    exact h4.trans h5
  have hP0 : P 0 = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 u := by
    have h4 : cell u u (ccwBubble k α h c lam i 0) (hcc 0) =
        cell u u (algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) (hr _) :=
      cell_congr (ccwBubble_zero_of_nonneg k α h c lam i (by omega))
    have h5 : cell u u (algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) (hr _) =
        (((c lam i)⁻¹ : kˣ) : k) • 𝟙 u := cell_algebraMap u _ (hr _)
    exact h4.trans h5
  have hP : ∀ j, 1 ≤ j → j < d → P j = -((((c lam i)⁻¹ : kˣ) : k) •
      ∑ a ∈ Finset.range j, P a ≫ β (d - 1 + (j - a))) := fun j hj1 hjd => by
    have hj0 : j ≠ 0 := by omega
    have h4 : cell u u (ccwBubble k α h c lam i j) (hcc j) =
        cell u u (-((((c lam i)⁻¹ : kˣ) : k) • ∑ a ∈ Finset.range j,
          ccwBubble k α h c lam i a * bubbleCW k α lam i (d - 1 + (j - a))))
          (neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
            mul_mem_cells (hcc a) (hcw _)))) :=
      cell_congr (ccwBubble_eq_neg_smul_sum k α h c lam i d hd hj0 hjd.le)
    have h5 := cell_sum (f := u) (g := u) (Finset.range j)
      (fun a => ccwBubble k α h c lam i a * bubbleCW k α lam i (d - 1 + (j - a)))
      (fun a => mul_mem_cells (hcc a) (hcw _))
    exact h4.trans (congrArg (fun z : u ⟶ u => -((((c lam i)⁻¹ : kˣ) : k) • z)) h5)
  -- the 2-morphisms
  let σ : f ⟶ g := cell f g (sigma k α lam i i) hσ
  let ψ : g ⟶ f := cell g f (-sigma' k α lam i i) (neg_mem hσ')
  let p : Fin d → (f ⟶ u) := fun t => cell f u (x ^ (t : ℕ) * ε) (hp t)
  let q : Fin d → (u ⟶ f) := fun t => cell u f (∑ f₂ ∈ Finset.range (d - t),
    ccwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂)) (hq t)
  refine ⟨σ, ψ, p, q,
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam i i),
    mk_mem_grading_deg _ _ _ (neg_mem (sigma'_mem_homogeneousPart hα lam i i)),
    fun t => mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [(-1, i)]) t)
      (gen_counit_mem_homogeneousPart C h (leftDeg C h) lam [] i []))
      (by simp only [wordAct_nil, hd]; ring)),
    fun t => mk_mem_grading_deg _ _ _ (Submodule.sum_mem _ fun f₂ hf₂ => ?_), ?_, ?_, ?_⟩
  · have hf₂' : f₂ < d - t := Finset.mem_range.1 hf₂
    have h5 : ((d - 1 - t - f₂ : ℕ) : ℤ) = (d : ℤ) - 1 - (t : ℕ) - f₂ := by omega
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (ccwBubble_mem_homogeneousPart c lam i f₂)
      (gen_lunit_mem_homogeneousPart (C := C) (h := h) lam [] i []))
      (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [(-1, i)]) _)) ?_
    simp only [wordAct_nil, hd, h5]
    ring
  · -- the relation on `E_i F_i 1_λ`
    have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
        extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    rw [hd, Int.toNat_natCast] at h3
    have h5 := cell_sum (f := f) (g := f) (Finset.range d)
      (fun t => x ^ t * ε * ∑ f₂ ∈ Finset.range (d - t),
        ccwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂))
      (fun t => mul_mem_cells (hp t) (hq t))
    let pq : ℕ → (f ⟶ f) := fun t => cell f f (x ^ t * ε *
      ∑ f₂ ∈ Finset.range (d - t), ccwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂))
      (mul_mem_cells (hp t) (hq t))
    have hs : ∑ t, p t ≫ q t = cell f f (∑ t ∈ Finset.range d, x ^ t * ε *
        ∑ f₂ ∈ Finset.range (d - t), ccwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂))
        (Submodule.sum_mem _ fun t _ => mul_mem_cells (hp t) (hq t)) :=
      (Fin.sum_univ_eq_sum_range pq d).trans h5.symm
    rw [hs]
    refine cell_eq_cell_iff.2 ?_
    have h4 : sigma k α lam i i * -sigma' k α lam i i + ∑ t ∈ Finset.range d, x ^ t * ε *
        ∑ f₂ ∈ Finset.range (d - t), ccwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂) - 1 =
        -(1 + sigma k α lam i i * sigma' k α lam i i -
          ∑ f₁ ∈ Finset.range d, ∑ f₂ ∈ Finset.range (d - f₁),
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
              ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
              gen k α lam [] (Gen.dot i) [(-1, i)] ^ (d - 1 - f₁ - f₂)) := by
      simp only [x, ε, η, Finset.mul_sum, mul_assoc, mul_neg]
      abel
    rw [h4]
    exact neg_mem h3
  · -- the relation on `F_i E_i 1_λ`
    have hmem : 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
        extendedRel k α h c lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    have hneg : (-(d : ℤ)).toNat = 0 := by omega
    simp only [hd, hneg, Finset.range_zero, Finset.sum_empty, sub_zero] at h3
    refine cell_eq_cell_iff.2 ?_
    have h4 : -sigma' k α lam i i * sigma k α lam i i - 1 =
        -(1 + sigma' k α lam i i * sigma k α lam i i) := by
      rw [neg_mul]; abel
    rw [h4]
    exact neg_mem h3
  · intro t s
    have key := sum_comp_eq_ite_of_invSeries P β d (c lam i : k) (((c lam i)⁻¹ : kˣ) : k)
      (Units.mul_inv _) hβ0 hβ1 hP0 hP t.2 s.2
    have h7 : (∑ f₂ ∈ Finset.range (d - t),
        ccwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂)) * (x ^ (s : ℕ) * ε) =
        ∑ f₂ ∈ Finset.range (d - t),
          ccwBubble k α h c lam i f₂ * bubbleCW k α lam i (d - 1 - t - f₂ + s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      simp only [x, ε, η, bubbleCW, mul_assoc, pow_add]
    have h8 := cell_sum (f := u) (g := u) (Finset.range (d - t))
      (fun f₂ => ccwBubble k α h c lam i f₂ * bubbleCW k α lam i (d - 1 - t - f₂ + s))
      (fun f₂ => mul_mem_cells (hcc f₂) (hcw _))
    have h6 : q t ≫ p s = ∑ f₂ ∈ Finset.range (d - t), P f₂ ≫ β (d - 1 - t - f₂ + s) :=
      (cell_congr h7).trans h8
    rw [h6, key]
    simp only [Fin.ext_iff]

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = -d ≤ 0`, the 1-morphism `F_i E_i 1_λ` splits into
`E_i F_i 1_λ` and `d` copies of `1_λ`. There are 2-morphisms `σ` (minus a sideways crossing)
from `F_i E_i 1_λ` to `E_i F_i 1_λ` and `ψ` (the other sideways crossing) back, of degree zero,
and for `t < d` 2-morphisms `p t` (`t` dots and a cap) from `F_i E_i 1_λ` to `1_λ` of degree
`-d_i (d - 1 - 2 t)` and `q t` (the sum over `f < d - t` of a fake bubble of degree `f`, a cup
and `d - 1 - t - f` dots) back, of the opposite degree, such that
`σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙`, `ψ ≫ σ = 𝟙`, `q t ≫ p t = 𝟙` and `q t ≫ p s = 0` for `t ≠ s`. -/
theorem U.exists_retracts_F_E (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (σ : U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2 ⟶
        U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1)
      (ψ : U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1 ⟶
        U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2)
      (p : Fin d → (U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2 ⟶
        U.word k α h Q c [] lam lam h0))
      (q : Fin d → (U.word k α h Q c [] lam lam h0 ⟶
        U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2)),
      σ ∈ Grading.deg _ _ 0 ∧ ψ ∈ Grading.deg _ _ 0 ∧
      (∀ t : Fin d, p t ∈ Grading.deg _ _ (-((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))))) ∧
      (∀ t : Fin d, q t ∈ Grading.deg _ _ ((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ)))) ∧
      σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 _ ∧ ψ ≫ σ = 𝟙 _ ∧
      ∀ t s, q t ≫ p s = if t = s then 𝟙 _ else 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  set f := U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2 with hf
  set g := U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1 with hg
  set u := U.word k α h Q c [] lam lam h0 with hu
  -- the diagrams
  let x : PreCell k (Letter I) (Gen I X (LeftGen I X)) := gen k α lam [(-1, i)] (Gen.dot i) []
  let ε : PreCell k (Letter I) (Gen I X (LeftGen I X)) := gen k α lam [] (Gen.lcounit i) []
  let η : PreCell k (Letter I) (Gen I X (LeftGen I X)) := gen k α lam [] (Gen.unit i) []
  have hx : x ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord [(-1, i, 1), (1, i, 1)]) (plainWord [(-1, i, 1), (1, i, 1)]) := by
    have h := gen_dot_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam [(-1, i)] i []
    simpa [plainWord] using h
  have hε : ε ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord [(-1, i, 1), (1, i, 1)]) (plainWord []) := by
    have h := gen_lcounit_mem_cells (k := k) (α := α) lam [] i []
    simpa [plainWord] using h
  have hη : η ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord []) (plainWord [(-1, i, 1), (1, i, 1)]) := by
    have h := gen_unit_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam [] i []
    simpa [plainWord] using h
  have hσ : sigma k α lam i i ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord [(1, i, 1), (-1, i, 1)])
        (plainWord [(-1, i, 1), (1, i, 1)]) := by
    have h := sigma_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam i i
    simpa [plainWord] using h
  have hσ' : sigma' k α lam i i ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord [(-1, i, 1), (1, i, 1)])
        (plainWord [(1, i, 1), (-1, i, 1)]) := by
    have h := sigma'_mem_cells (k := k) (α := α) lam i i
    simpa [plainWord] using h
  have hcw : ∀ j, cwBubble k α h c lam i j ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord []) (plainWord []) := fun j => by
    have h := cwBubble_mem_cells (k := k) (α := α) h c lam i j
    simpa [plainWord] using h
  have hcc : ∀ m, bubbleCCW k α lam i m ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord []) (plainWord []) := fun m => by
    have h := bubbleCCW_mem_cells (k := k) (α := α) lam i m
    simpa [plainWord] using h
  have hp : ∀ t : ℕ, x ^ t * ε ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord [(-1, i, 1), (1, i, 1)]) (plainWord []) :=
    fun t => mul_mem_cells (pow_mem_cells hx t) hε
  have hq : ∀ t : ℕ, ∑ f₂ ∈ Finset.range (d - t),
      cwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord [])
        (plainWord [(-1, i, 1), (1, i, 1)]) :=
    fun t => Submodule.sum_mem _ fun f₂ _ =>
      mul_mem_cells (mul_mem_cells (hcw f₂) hη) (pow_mem_cells hx _)
  have hr : ∀ r : k, algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X))) r ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord [])
        (plainWord []) := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_cells _ _)
  -- the bubbles, as endomorphisms of the identity 1-morphism
  let P : ℕ → (u ⟶ u) := fun j => cell u u (cwBubble k α h c lam i j) (hcw j)
  let β : ℕ → (u ⟶ u) := fun m => cell u u (bubbleCCW k α lam i m) (hcc m)
  have hβ0 : ∀ m, m + 1 < d → β m = 0 := fun m hm => by
    have hmem : bubbleCCW k α lam i m ∈ extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩))))))
    exact cell_eq_zero_iff.2 (mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem))
  have hβ1 : 0 < d → β (d - 1) = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 u := fun hd0 => by
    have hm1 : ((d - 1 : ℕ) : ℤ) = -h i lam - 1 := by omega
    have hmem : bubbleCCW k α lam i (d - 1) - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k) ∈
        extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, d - 1, hm1, rfl, rfl, rfl⟩)))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    have h4 : cell u u (bubbleCCW k α lam i (d - 1)) (hcc (d - 1)) =
        cell u u (algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) (hr _) := cell_eq_cell_iff.2 h3
    have h5 : cell u u (algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) (hr _) =
        (((c lam i)⁻¹ : kˣ) : k) • 𝟙 u := cell_algebraMap u _ (hr _)
    exact h4.trans h5
  have hP0 : P 0 = (c lam i : k) • 𝟙 u := by
    have h4 : cell u u (cwBubble k α h c lam i 0) (hcw 0) =
        cell u u (algebraMap k _ (c lam i : k)) (hr _) :=
      cell_congr (cwBubble_zero_of_nonpos k α h c lam i (by omega))
    have h5 : cell u u (algebraMap k _ (c lam i : k)) (hr _) = (c lam i : k) • 𝟙 u :=
      cell_algebraMap u _ (hr _)
    exact h4.trans h5
  have hP : ∀ j, 1 ≤ j → j < d → P j = -((c lam i : k) •
      ∑ a ∈ Finset.range j, P a ≫ β (d - 1 + (j - a))) := fun j hj1 hjd => by
    have hj0 : j ≠ 0 := by omega
    have h4 : cell u u (cwBubble k α h c lam i j) (hcw j) =
        cell u u (-((c lam i : k) • ∑ a ∈ Finset.range j,
          cwBubble k α h c lam i a * bubbleCCW k α lam i (d - 1 + (j - a))))
          (neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
            mul_mem_cells (hcw a) (hcc _)))) :=
      cell_congr (cwBubble_eq_neg_smul_sum k α h c lam i d hd hj0 hjd.le)
    have h5 := cell_sum (f := u) (g := u) (Finset.range j)
      (fun a => cwBubble k α h c lam i a * bubbleCCW k α lam i (d - 1 + (j - a)))
      (fun a => mul_mem_cells (hcw a) (hcc _))
    exact h4.trans (congrArg (fun z : u ⟶ u => -((c lam i : k) • z)) h5)
  -- the 2-morphisms
  let σ : f ⟶ g := cell f g (-sigma' k α lam i i) (neg_mem hσ')
  let ψ : g ⟶ f := cell g f (sigma k α lam i i) hσ
  let p : Fin d → (f ⟶ u) := fun t => cell f u (x ^ (t : ℕ) * ε) (hp t)
  let q : Fin d → (u ⟶ f) := fun t => cell u f (∑ f₂ ∈ Finset.range (d - t),
    cwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂)) (hq t)
  refine ⟨σ, ψ, p, q,
    mk_mem_grading_deg _ _ _ (neg_mem (sigma'_mem_homogeneousPart hα lam i i)),
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam i i),
    fun t => mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [(-1, i)] i []) t)
      (gen_lcounit_mem_homogeneousPart (C := C) (h := h) lam [] i []))
      (by simp only [wordAct_nil, hd]; ring)),
    fun t => mk_mem_grading_deg _ _ _ (Submodule.sum_mem _ fun f₂ hf₂ => ?_), ?_, ?_, ?_⟩
  · have hf₂' : f₂ < d - t := Finset.mem_range.1 hf₂
    have h5 : ((d - 1 - t - f₂ : ℕ) : ℤ) = (d : ℤ) - 1 - (t : ℕ) - f₂ := by omega
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (cwBubble_mem_homogeneousPart c lam i f₂)
      (gen_unit_mem_homogeneousPart C h (leftDeg C h) lam [] i []))
      (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [(-1, i)] i []) _)) ?_
    simp only [wordAct_nil, hd, h5]
    ring
  · -- the relation on `F_i E_i 1_λ`
    have hmem : 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
        extendedRel k α h c lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    rw [hd, neg_neg, Int.toNat_natCast] at h3
    have h5 := cell_sum (f := f) (g := f) (Finset.range d)
      (fun t => x ^ t * ε * ∑ f₂ ∈ Finset.range (d - t),
        cwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂))
      (fun t => mul_mem_cells (hp t) (hq t))
    let pq : ℕ → (f ⟶ f) := fun t => cell f f (x ^ t * ε *
      ∑ f₂ ∈ Finset.range (d - t), cwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂))
      (mul_mem_cells (hp t) (hq t))
    have hs : ∑ t, p t ≫ q t = cell f f (∑ t ∈ Finset.range d, x ^ t * ε *
        ∑ f₂ ∈ Finset.range (d - t), cwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂))
        (Submodule.sum_mem _ fun t _ => mul_mem_cells (hp t) (hq t)) :=
      (Fin.sum_univ_eq_sum_range pq d).trans h5.symm
    rw [hs]
    refine cell_eq_cell_iff.2 ?_
    have h4 : -sigma' k α lam i i * sigma k α lam i i + ∑ t ∈ Finset.range d, x ^ t * ε *
        ∑ f₂ ∈ Finset.range (d - t), cwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂) - 1 =
        -(1 + sigma' k α lam i i * sigma k α lam i i -
          ∑ g₁ ∈ Finset.range d, ∑ g₂ ∈ Finset.range (d - g₁),
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
              cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
              gen k α lam [(-1, i)] (Gen.dot i) [] ^ (d - 1 - g₁ - g₂)) := by
      simp only [x, ε, η, Finset.mul_sum, mul_assoc, neg_mul]
      abel
    rw [h4]
    exact neg_mem h3
  · -- the relation on `E_i F_i 1_λ`
    have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
        extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    have hneg : (-(d : ℤ)).toNat = 0 := by omega
    simp only [hd, hneg, Finset.range_zero, Finset.sum_empty, sub_zero] at h3
    refine cell_eq_cell_iff.2 ?_
    have h4 : sigma k α lam i i * -sigma' k α lam i i - 1 =
        -(1 + sigma k α lam i i * sigma' k α lam i i) := by
      rw [mul_neg]; abel
    rw [h4]
    exact neg_mem h3
  · intro t s
    have key := sum_comp_eq_ite_of_invSeries P β d (((c lam i)⁻¹ : kˣ) : k) (c lam i : k)
      (Units.inv_mul _) hβ0 hβ1 hP0 hP t.2 s.2
    have h7 : (∑ f₂ ∈ Finset.range (d - t),
        cwBubble k α h c lam i f₂ * η * x ^ (d - 1 - t - f₂)) * (x ^ (s : ℕ) * ε) =
        ∑ f₂ ∈ Finset.range (d - t),
          cwBubble k α h c lam i f₂ * bubbleCCW k α lam i (d - 1 - t - f₂ + s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      simp only [x, ε, η, bubbleCCW, mul_assoc, pow_add]
    have h8 := cell_sum (f := u) (g := u) (Finset.range (d - t))
      (fun f₂ => cwBubble k α h c lam i f₂ * bubbleCCW k α lam i (d - 1 - t - f₂ + s))
      (fun f₂ => mul_mem_cells (hcw f₂) (hcc _))
    have h6 : q t ≫ p s = ∑ f₂ ∈ Finset.range (d - t), P f₂ ≫ β (d - 1 - t - f₂ + s) :=
      (cell_congr h7).trans h8
    rw [h6, key]
    simp only [Fin.ext_iff]

end Retracts

end KacMoody
