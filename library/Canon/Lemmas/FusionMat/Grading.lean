/-
Gradings of the matrix model: a degree function on the labels that is multiplicative for the
fusion rules grades the monoidal category of `Canon.FusionMat.Monoidal`.
-/
import Canon.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Channel
import Canon.Lemmas.FusionMat.Monoidal
import Canon.Lemmas.TensorCat.Grading
import Canon.TensorCat.Graded

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace FusionMat

open scoped Classical

attribute [local instance] Obj.fintype

variable {k : Type v} [CommRing k] {S : Type u} {G : Type w}

/-- The objects of the matrix model that are homogeneous of degree `g` for a degree function
on the labels: every non-zero summand has a label of degree `g`. -/
def homogeneous (deg : S → G) (g : G) : ObjectProperty (Obj k S) :=
  fun X => ∀ (i : X.1) (s : S), X.2.2 i = some s → deg s = g

/-- The simple object of a label is homogeneous of the degree of the label. -/
theorem homogeneous_unitObj (deg : S → G) (s : S) :
    homogeneous (k := k) deg (deg s) (unitObj s) := by
  intro i t ht
  have h : (some s : Option S) = some t := ht
  rw [Option.some.inj h]

/-- The simple object of a label is homogeneous of no other degree than that of its label. -/
theorem homogeneous_unitObj_iff (deg : S → G) (s : S) (g : G) :
    homogeneous (k := k) deg g (unitObj s) ↔ deg s = g :=
  ⟨fun h => h PUnit.unit s rfl, fun h => h ▸ homogeneous_unitObj deg s⟩

/-- There is no non-zero morphism between homogeneous objects of different degrees. -/
theorem eq_zero_of_homogeneous {deg : S → G} {g h : G} (hgh : g ≠ h) {X Y : Obj k S}
    (hX : homogeneous deg g X) (hY : homogeneous deg h Y) (f : X ⟶ Y) : f = 0 := by
  refine hom_ext fun i j => ?_
  rw [zero_val]
  refine val_eq_zero f fun hc => ?_
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hc.2
  exact hgh ((hX i s hs).symm.trans (hY j s (hc.1.symm.trans hs)))

/-- An object that is a direct sum of homogeneous objects of degree `g`, exhibited by
projections and inclusions that add up to the identity, is homogeneous of degree `g`. -/
theorem homogeneous_of_total [Nontrivial k] {deg : S → G} {g : G} {J : Type*} [Fintype J]
    {X : Obj k S} {Y : J → Obj k S} (π : ∀ j, X ⟶ Y j) (ι : ∀ j, Y j ⟶ X)
    (total : ∑ j, π j ≫ ι j = 𝟙 X) (hY : ∀ j, homogeneous deg g (Y j)) :
    homogeneous deg g X := by
  intro i s hs
  by_contra hne
  have h1 : (𝟙 X : X ⟶ X).1 i i = 1 := by
    rw [id_val, if_pos ⟨rfl, by rw [hs]; exact Option.some_ne_none s⟩]
  rw [← total, sum_val] at h1
  have h0 : ∀ j, (π j ≫ ι j).1 i i = 0 := by
    intro j
    rw [comp_val]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [val_eq_zero (π j), zero_mul]
    intro hc
    exact hne (hY j q s (hc.1.symm.trans hs))
  rw [Finset.sum_eq_zero fun j _ => h0 j] at h1
  exact zero_ne_one h1

/-- A retract of a homogeneous object is homogeneous of the same degree. -/
theorem homogeneous_of_retract [Nontrivial k] {deg : S → G} {g : G} {X Y : Obj k S}
    (i : Y ⟶ X) (r : X ⟶ Y) (h : i ≫ r = 𝟙 Y) (hX : homogeneous deg g X) :
    homogeneous deg g Y := by
  intro j s hs
  by_contra hne
  have h1 : (𝟙 Y : Y ⟶ Y).1 j j = 1 := by
    rw [id_val, if_pos ⟨rfl, by rw [hs]; exact Option.some_ne_none s⟩]
  rw [← h, comp_val] at h1
  have h0 : ∑ q, i.1 j q * r.1 q j = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [val_eq_zero i, zero_mul]
    intro hc
    exact hne (hX q s (hc.1.symm.trans hs))
  rw [h0] at h1
  exact zero_ne_one h1

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

omit [DecidableEq S] in
/-- The tensor product of homogeneous objects of degrees `g` and `h` is homogeneous of degree
`g * h`, when the degree is multiplicative for the fusion rules. -/
theorem homogeneous_tensorObj [Mul G] {deg : S → G}
    (hN : ∀ s t u, N s t u → deg u = deg s * deg t) {g h : G} {X Y : Obj k S}
    (hX : homogeneous deg g X) (hY : homogeneous deg h Y) :
    homogeneous deg (g * h) (tensorObj N X Y) := by
  rintro ⟨i, j, u⟩ v hv
  have hv' : tensorLabel N (X.2.2 i) (Y.2.2 j) u = some v := hv
  rcases hs : X.2.2 i with _ | s
  · rw [hs] at hv'
    exact absurd hv' (by simp [tensorLabel])
  rcases ht : Y.2.2 j with _ | t
  · rw [hs, ht] at hv'
    exact absurd hv' (by simp [tensorLabel])
  rw [hs, ht] at hv'
  simp only [tensorLabel] at hv'
  split_ifs at hv' with hc
  rw [← Option.some.inj hv', hN s t u hc, hX i s hs, hY j t ht]

variable (F F' : S → S → S → S → S → S → k) (e : S)

/-- The grading of the matrix model by a degree function on the labels that is multiplicative
for the fusion rules: an object is homogeneous of degree `g` when each of its non-zero summands
has a label of degree `g`. -/
noncomputable def grading [Nontrivial k] [Group G] (h : Coherent N F F' e) (deg : S → G)
    (hN : ∀ s t u, N s t u → deg u = deg s * deg t) :
    @TensorCat.Grading G _ (Obj k S) _ _ (monoidalCategory N F F' e h) :=
  letI := monoidalCategory N F F' e h
  haveI := monoidalPreadditiveB N F F' e h
  TensorCat.Grading.ofTensorAdditive (homogeneous deg)
    (tensor_mem := fun hX hY => homogeneous_tensorObj N hN hX hY)
    (eq_zero_of_ne := fun hgh _ _ hX hY f => eq_zero_of_homogeneous hgh hX hY f)
    (exists_decomposition := fun X => by
      obtain ⟨n, l, ι, π, h1, h2, h3⟩ := exists_decomposition X
      refine ⟨n, fun i => deg (l i), fun i => unitObj (l i),
        { pt := X
          π := π
          ι := ι
          ι_π := fun i j => ?_ }, fun i => homogeneous_unitObj deg (l i),
        ⟨isBilimitOfTotal _ h3⟩, ⟨Iso.refl _⟩⟩
      by_cases hij : i = j
      · subst hij
        rw [dif_pos rfl, eqToHom_refl]
        exact h1 i
      · rw [dif_neg hij]
        exact h2 i j hij)
    (biproduct_mem := fun g _ _ b hb hY =>
      homogeneous_of_total b.π b.ι (IsBilimit.total hb) hY)

end FusionMat
