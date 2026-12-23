/-
The maps of correspondences of abelian groups on polyvectors.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.Triangle
import Canon.Lemmas.FurtherTheory.OddTheory.Volume

/-!
# Correspondences

A correspondence `E → G ← F` of finitely generated abelian groups with `E` free gives a linear map
from the polyvectors of the space of homomorphisms `E → ℂ` to those of the space of homomorphisms
`F → ℂ`: pull back along `E → G` by means of the volume polyvector of `G`, and restrict to `F`.
Exact triangles go to composites.

## Main definitions

* `FurtherTheory.OddTheory.pull f`: the map of restriction along `f`.
* `FurtherTheory.OddTheory.cut f`: contraction by the values at the image of a basis under `f`.
* `FurtherTheory.OddTheory.corr i j`: the map of a correspondence.

## Main results

* `FurtherTheory.OddTheory.corr_corr`: composites.
* `FurtherTheory.OddTheory.corr_of_bijective`: the map if `E → G` is an isomorphism.
* `FurtherTheory.OddTheory.corr_pull`: isomorphic correspondences.
* `FurtherTheory.OddTheory.corr_prodMap`: products.
-/

open Module

noncomputable section

namespace FurtherTheory.OddTheory

variable {E F G M U U' : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup M]
  [AddCommGroup U] [AddCommGroup U']

/-- The map of restriction along a homomorphism on polyvectors. -/
def pull (f : U →+ U') : Polyvector (U' →+ ℂ) →ₐ[ℂ] Polyvector (U →+ ℂ) :=
  push (restrict f)

theorem pull_pull {U'' : Type*} [AddCommGroup U''] (f : U →+ U') (g : U' →+ U'')
    (x : Polyvector (U'' →+ ℂ)) : pull f (pull g x) = pull (g.comp f) x :=
  push_push _ _ _

theorem pull_id (x : Polyvector (U →+ ℂ)) : pull (AddMonoidHom.id U) x = x :=
  push_id x

theorem pull_mem_flat (g : U →+ U') {u : U} (h : g u = 0) (x : Polyvector (U' →+ ℂ)) :
    pull g x ∈ flat (eval u) := by
  refine push_mem_flat ?_ x
  rw [eval_comp_restrict, h]
  exact LinearMap.ext fun φ => map_zero φ

section Cut

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Contraction by the values at the images of a basis. -/
def cut (f : M →+ U) : Module.End ℂ (Polyvector (U →+ ℂ)) :=
  contract (boxes fun k => eval (f (Module.Free.chooseBasis ℤ M k)))

/-- The contraction does not depend on the basis. -/
theorem cut_eq {κ : Type*} [Fintype κ] (b : Basis κ ℤ M) (f : M →+ U) :
    cut f = contract (boxes fun k => eval (f (b k))) := by
  classical
  let e := b.indexEquiv (Module.Free.chooseBasis ℤ M)
  let b' := (Module.Free.chooseBasis ℤ M).reindex e.symm
  let a : Matrix κ κ ℤ := (b'.toMatrix b).transpose
  have h₁ : boxes (fun k => eval (f (Module.Free.chooseBasis ℤ M k))) =
      boxes fun k => eval (f (b' k)) := by
    rw [← boxes_comp_equiv e]
    simp only [b', Basis.reindex_apply, Equiv.symm_symm]
    rfl
  have h₂ : (fun k => eval (f (b k))) = fun k => ∑ j, a.map (Int.castRingHom ℂ) k j •
      eval (f (b' j)) := by
    refine funext fun k => LinearMap.ext fun φ => ?_
    have h := congrArg (φ.comp f) (b'.sum_repr (b k))
    rw [map_sum] at h
    refine h.symm.trans ?_
    simp [a, eval, Basis.toMatrix_apply]
  have h₃ : (a.map (Int.castRingHom ℂ)).det ^ 2 = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose, ← Basis.det_apply,
      ← map_pow]
    rcases Int.isUnit_iff.1 (b'.isUnit_det b) with h | h <;> rw [h] <;> simp
  rw [cut, h₁, h₂, boxes_sum_smul, h₃, one_smul]

theorem cut_pull (f : M →+ U) (g : U →+ U') (x : Polyvector (U' →+ ℂ)) :
    cut f (pull g x) = pull g (cut (g.comp f) x) :=
  contract_push _ _ _

theorem cut_mul_pull {f : M →+ U} {g : U →+ U'} (h : ∀ m, g (f m) = 0) (x : Polyvector (U →+ ℂ))
    (y : Polyvector (U' →+ ℂ)) : cut f (x * pull g y) = cut f x * pull g y :=
  contract_boxes_mul _ x fun _ => pull_mem_flat g (h _) y

theorem cut_pull_mul {f : M →+ U} {g : U →+ U'} (h : ∀ m, g (f m) = 0) (x : Polyvector (U' →+ ℂ))
    (y : Polyvector (U →+ ℂ)) : cut f (pull g x * y) = pull g x * cut f y :=
  contract_boxes_mul_left _ y fun _ => pull_mem_flat g (h _) x

theorem cut_cut {M' : Type*} [AddCommGroup M'] [Module.Free ℤ M'] [Module.Finite ℤ M'] (f : M →+ U)
    (g : M' →+ U) (x : Polyvector (U →+ ℂ)) : cut f (cut g x) = cut g (cut f x) := by
  rw [cut, cut, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

theorem cut_prod {M' : Type*} [AddCommGroup M'] [Module.Free ℤ M'] [Module.Finite ℤ M']
    (f : M × M' →+ U) (x : Polyvector (U →+ ℂ)) :
    cut f x = cut (f.comp (.inl M M')) (cut (f.comp (.inr M M')) x) := by
  have h : (fun k => eval (f ((Module.Free.chooseBasis ℤ M).prod
      (Module.Free.chooseBasis ℤ M') k))) =
      Sum.elim (fun k => eval (f.comp (.inl M M') (Module.Free.chooseBasis ℤ M k)))
        fun k => eval (f.comp (.inr M M') (Module.Free.chooseBasis ℤ M' k)) := by
    refine funext fun k => ?_
    rcases k with k | k
    · exact congrArg (fun m => eval (f m)) (by simp [Basis.prod_apply])
    · exact congrArg (fun m => eval (f m)) (by simp [Basis.prod_apply])
  rw [cut_eq ((Module.Free.chooseBasis ℤ M).prod (Module.Free.chooseBasis ℤ M')), h, boxes_sumElim,
    map_mul, Module.End.mul_apply, cut, cut]

end Cut

theorem pull_volume_mul_comm [Module.Finite ℤ U'] (g : U →+ U') (x : Polyvector (U →+ ℂ)) :
    pull g (volume U') * x = x * pull g (volume U') := by
  obtain ⟨n, b, hb⟩ := exists_rationalBasis U'
  rw [pull, push_volume hb, smul_mul_assoc, mul_smul_comm,
    Subalgebra.mem_center_iff.1 (boxes (restrict g ∘ dualBasis hb)).2 x]

variable [Module.Free ℤ E] [Module.Finite ℤ E] [Module.Finite ℤ G]

/-- The map of a correspondence `E → G ← F`. -/
def corr (i : E →+ G) (j : F →+ G) : Polyvector (E →+ ℂ) →ₗ[ℂ] Polyvector (F →+ ℂ) :=
  (pull ((AddMonoidHom.inl G E).comp j)).toLinearMap ∘ₗ cut ((-i).prod (.id E)) ∘ₗ
    LinearMap.mulLeft ℂ (pull (.fst G E) (volume G)) ∘ₗ (pull (.snd G E)).toLinearMap

theorem corr_apply (i : E →+ G) (j : F →+ G) (x : Polyvector (E →+ ℂ)) :
    corr i j x = pull ((AddMonoidHom.inl G E).comp j) (cut ((-i).prod (.id E))
      (pull (.fst G E) (volume G) * pull (.snd G E) x)) :=
  rfl

/-- The volume polyvector of the last group of an exact triangle. -/
theorem cut_volume_prod {A B Q : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Q]
    [Module.Finite ℤ A] [Module.Finite ℤ B] [Module.Finite ℤ Q] [Module.Free ℤ M]
    [Module.Finite ℤ M] {a : M →+ A} {b : M →+ B} {f : A →+ Q} {g : B →+ Q}
    (h : IsExactTriangle a b f g) :
    cut (a.prod (-b)) (volume (A × B)) = pull (f.coprod g) (volume Q) := by
  refine contract_volume (Module.Free.chooseBasis ℤ M) (fun u => ⟨fun hu => ?_, ?_⟩)
    (fun hi y => ?_) fun hi => ?_
  · have hu' : f u.1 = g (-u.2) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hu
    obtain ⟨z, h₁, h₂⟩ := (h.eq_iff _ _).1 hu'
    exact ⟨z, Prod.ext h₁ (neg_eq_iff_eq_neg.2 h₂)⟩
  · rintro ⟨z, rfl⟩
    have := (h.eq_iff (a z) (b z)).2 ⟨z, rfl, rfl⟩
    simp [this]
  · obtain ⟨u, v, hy⟩ := h.exists_add_eq (fun z ha hb => hi (by simp [ha, hb])) y
    exact ⟨(u, v), hy⟩
  · rw [injective_iff_map_eq_zero] at hi
    push Not at hi
    obtain ⟨z, hz, hz0⟩ := hi
    obtain ⟨φ, hφ, hf, hg⟩ := h.exists_hom z hz0 (congrArg Prod.fst hz)
      (neg_eq_zero.1 (congrArg Prod.snd hz))
    refine ⟨φ, hφ, AddMonoidHom.ext fun u => ?_⟩
    simp [hf, hg]

/-- The map of a composite of correspondences. -/
theorem corr_corr {A B Q F' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Q]
    [AddCommGroup F'] [Module.Finite ℤ A] [Module.Finite ℤ B] [Module.Finite ℤ Q] [Module.Free ℤ M]
    [Module.Finite ℤ M] {i : E →+ A} {a : M →+ A} {b : M →+ B} {j : F' →+ B} {f : A →+ Q}
    {g : B →+ Q} (h : IsExactTriangle a b f g) (x : Polyvector (E →+ ℂ)) :
    corr b j (corr i a x) = corr (f.comp i) (g.comp j) x := by
  let p : (A × B) × E →+ A × E := ((AddMonoidHom.fst A B).comp (.fst _ _)).prod (.snd _ _)
  let q : (A × B) × E →+ B := (AddMonoidHom.snd A B).comp (.fst _ _)
  let π : B × M →+ (A × B) × E := ((a.comp (.snd B M)).prod (.fst B M)).prod 0
  let ε : E →+ (A × B) × E := ((-i).prod 0).prod (.id E)
  let R : (A × B) × E →+ Q × E := ((f.coprod g).comp (.fst _ _)).prod (.snd _ _)
  let s : F' →+ (A × B) × E := (AddMonoidHom.prod 0 j).prod 0
  let l : M →+ (A × B) × E := (a.prod (-b)).prod 0
  have hπ : π.comp ((-b).prod (.id M)) = l := by
    ext m <;> simp [π, l]
  have hs : π.comp ((AddMonoidHom.inl B M).comp j) = s := by
    ext m <;> simp [π, s]
  have hε : p.comp ε = (-i).prod (.id E) := by
    ext m <;> simp [p, ε]
  have e₁ : corr b j (corr i a x) = pull s (cut l (cut ε (pull q (volume B) *
      (pull ((AddMonoidHom.fst A B).comp (.fst _ E)) (volume A) * pull (.snd _ E) x)))) := by
    have h₁ : ∀ z, pull (.snd B M) (pull ((AddMonoidHom.inl A E).comp a) z) = pull π (pull p z) :=
      fun z => by
        rw [pull_pull, pull_pull]
        rfl
    have h₂ : pull (.fst B M) (volume B) = pull π (pull q (volume B)) := by
      rw [pull_pull]
      rfl
    rw [corr_apply, corr_apply, h₁, h₂, ← map_mul, cut_pull, pull_pull, hπ, hs, ← hε, ← cut_pull,
      ← cut_pull_mul fun _ => rfl, map_mul (pull p), pull_pull, pull_pull]
    rfl
  have e₂ : corr (f.comp i) (g.comp j) x = pull s (cut ε (cut l
      (pull (.fst (A × B) E) (volume (A × B)) * pull (.snd _ E) x))) := by
    have hR : R.comp ε = (-(f.comp i)).prod (.id E) := by
      ext m <;> simp [R, ε]
    have hs' : (AddMonoidHom.inl Q E).comp (g.comp j) = R.comp s := by
      ext m <;> simp [R, s]
    have hl : (AddMonoidHom.fst (A × B) E).comp l = a.prod (-b) := rfl
    have h₁ : pull R (pull (.fst Q E) (volume Q)) =
        cut l (pull (.fst (A × B) E) (volume (A × B))) := by
      rw [cut_pull, hl, cut_volume_prod h, pull_pull, pull_pull]
      rfl
    have h₂ : pull R (pull (.snd Q E) x) = pull (.snd (A × B) E) x := by
      rw [pull_pull]
      rfl
    rw [corr_apply, hs', ← pull_pull, ← hR, ← cut_pull, map_mul (pull R), h₁, h₂,
      ← cut_mul_pull fun _ => rfl]
  rw [e₁, e₂, cut_cut ε l, volume_prod]
  have hv : pull (.fst (A × B) E) (push (restrict (.fst A B)) (volume A) *
      push (restrict (.snd A B)) (volume B)) =
        pull ((AddMonoidHom.fst A B).comp (.fst _ E)) (volume A) * pull q (volume B) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (pull_pull _ _ _) (pull_pull _ _ _)
  rw [hv, ← pull_volume_mul_comm q, mul_assoc]

/-- The volume polyvector of the zero group. -/
theorem volume_of_subsingleton (Q : Type*) [AddCommGroup Q] [Module.Finite ℤ Q] [Subsingleton Q] :
    volume Q = 1 := by
  have h : Function.Bijective fun (φ : Q →+ ℂ) (k : Empty) => φ (k.elim : Q) :=
    ⟨fun φ ψ _ => AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero],
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  rw [volume_eq h, boxes_of_isEmpty, Subsingleton.elim (AddSubgroup.closure _) ⊤,
    AddSubgroup.index_top]
  simp

/-- An isomorphism of groups carries one volume polyvector to the other. -/
theorem pull_volume [Module.Finite ℤ U] [Module.Finite ℤ U'] {e : U →+ U'}
    (he : Function.Bijective e) : pull e (volume U') = volume U := by
  have h := contract_volume (Basis.empty Unit (ι := Empty) (R := ℤ)) (f := (0 : Unit →+ U)) (p := e)
    (fun u => ⟨fun hu => ⟨0, ((injective_iff_map_eq_zero e).1 he.1 u hu).symm⟩, ?_⟩)
    (fun _ => he.2) fun h => absurd (Function.injective_of_subsingleton _) h
  · rw [boxes_of_isEmpty, map_one] at h
    exact h.symm
  · rintro ⟨z, rfl⟩
    exact map_zero e

/-- Contraction of the volume polyvector by a basis of the group. -/
theorem cut_volume_of_bijective {f : E →+ G} (hf : Function.Bijective f) :
    cut f (volume G) = 1 := by
  have h := contract_volume (Module.Free.chooseBasis ℤ E) (f := f) (p := (0 : G →+ Unit))
    (fun u => ⟨fun _ => hf.2 u, fun _ => rfl⟩) (fun _ y => ⟨0, rfl⟩) fun h => absurd hf.1 h
  refine h.trans ?_
  rw [volume_of_subsingleton]
  exact map_one _

/-- A correspondence between zero groups has the map zero if there are homomorphisms from the group
in the middle to the complex numbers. -/
theorem corr_of_subsingleton [Subsingleton E] [Subsingleton F] {φ : G →+ ℂ} (hφ : φ ≠ 0)
    (i : E →+ G) (j : F →+ G) (x : Polyvector (E →+ ℂ)) : corr i j x = 0 := by
  have hv : pull j (volume G) = 0 := by
    obtain ⟨n, b, hb⟩ := exists_rationalBasis G
    rw [pull, push_volume hb, boxes_eq_zero fun h => hφ ?_]
    · exact smul_zero _
    · have : Subsingleton (F →+ ℂ) :=
        ⟨fun ψ ψ' => AddMonoidHom.ext fun y => by rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
      have : IsEmpty (Fin n) := ⟨fun k => h.ne_zero k (Subsingleton.elim _ _)⟩
      exact hb.1 (Subsingleton.elim _ _)
  have hc : cut ((-i).prod (.id E)) = 1 := by
    rw [cut_eq (Basis.empty E (ι := Empty) (R := ℤ)), boxes_of_isEmpty, map_one]
  have hj : (AddMonoidHom.fst G E).comp ((AddMonoidHom.inl G E).comp j) = j := rfl
  rw [corr_apply, hc, Module.End.one_apply, map_mul, pull_pull, hj, hv, zero_mul]

/-- The map of a correspondence whose first map is an isomorphism is a restriction. -/
theorem corr_of_bijective {i : E →+ G} (hi : Function.Bijective i) {j : F →+ G} {r : F →+ E}
    (hr : i.comp r = j) (x : Polyvector (E →+ ℂ)) : corr i j x = pull r x := by
  let e := AddEquiv.ofBijective i hi
  let β : G × E →+ E := (e.symm.toAddMonoidHom.comp (.fst G E)) + .snd G E
  have h₁ : pull (.fst G E) (volume G) * pull (.snd G E) x =
      pull (.fst G E) (volume G) * pull β x := by
    refine push_volume_mul_push _ (fun φ => ⟨-φ.comp e.symm.toAddMonoidHom, ?_⟩) x
    ext
    simp [restrict, β]
  have h₂ : ∀ m, β ((-i).prod (.id E) m) = 0 := fun m => by
    have : e.symm (i m) = m := e.symm_apply_apply m
    simp [β, this]
  have h₃ : cut ((-i).prod (.id E)) (pull (.fst G E) (volume G)) = 1 := by
    have hi' : Function.Bijective (-i) := (Equiv.neg G).bijective.comp hi
    have e₁ : (AddMonoidHom.fst G E).comp ((-i).prod (.id E)) = -i := rfl
    rw [cut_pull, e₁, cut_volume_of_bijective hi', map_one]
  have h₄ : β.comp ((AddMonoidHom.inl G E).comp j) = r := by
    ext y
    have : e.symm (j y) = r y := by
      rw [← hr]
      exact e.symm_apply_apply _
    simp [β, this]
  rw [corr_apply, h₁, cut_mul_pull h₂, h₃, one_mul, pull_pull, h₄]

/-- Isomorphic correspondences have isomorphic maps. -/
theorem corr_pull {E' F' G' : Type*} [AddCommGroup E'] [AddCommGroup F'] [AddCommGroup G']
    [Module.Free ℤ E'] [Module.Finite ℤ E'] [Module.Finite ℤ G'] {i : E →+ G} {j : F →+ G}
    {i' : E' →+ G'} {j' : F' →+ G'} {a : E →+ E'} {b : F →+ F'} {c : G →+ G'}
    (ha : Function.Bijective a) (hc : Function.Bijective c) (hi : i'.comp a = c.comp i)
    (hj : j'.comp b = c.comp j) (x : Polyvector (E' →+ ℂ)) :
    corr i j (pull a x) = pull b (corr i' j' x) := by
  let t : G × E →+ G' × E' := c.prodMap a
  have h₁ : pull (.fst G E) (volume G) * pull (.snd G E) (pull a x) =
      pull t (pull (.fst G' E') (volume G') * pull (.snd G' E') x) := by
    rw [← pull_volume hc, map_mul, pull_pull, pull_pull, pull_pull, pull_pull]
    rfl
  have h₂ : cut (t.comp ((-i).prod (.id E))) = cut ((-i').prod (.id E')) := by
    rw [cut_eq ((Module.Free.chooseBasis ℤ E).map (AddEquiv.ofBijective a ha).toIntLinearEquiv),
      cut]
    congr 3
    refine funext fun k => ?_
    refine congrArg eval (Prod.ext ?_ rfl)
    have := DFunLike.congr_fun hi (Module.Free.chooseBasis ℤ E k)
    exact (map_neg c _).trans (congrArg Neg.neg this.symm)
  have h₃ : t.comp ((AddMonoidHom.inl G E).comp j) = ((AddMonoidHom.inl G' E').comp j').comp b := by
    rw [AddMonoidHom.comp_assoc, hj]
    ext y <;> simp [t]
  rw [corr_apply, h₁, cut_pull, pull_pull, h₂, h₃, ← pull_pull, corr_apply]

/-- The map of a product of correspondences. -/
theorem corr_prodMap {E' F' G' : Type*} [AddCommGroup E'] [AddCommGroup F'] [AddCommGroup G']
    [Module.Free ℤ E'] [Module.Finite ℤ E'] [Module.Finite ℤ G'] (i : E →+ G) (j : F →+ G)
    (i' : E' →+ G') (j' : F' →+ G') (x : Polyvector (E →+ ℂ)) (y : Polyvector (E' →+ ℂ)) :
    corr (i.prodMap i') (j.prodMap j') (pull (.fst E E') x * pull (.snd E E') y) =
      pull (.fst F F') (corr i j x) * pull (.snd F F') (corr i' j' y) := by
  let p : (G × G') × E × E' →+ G × E := ((AddMonoidHom.fst G G').comp (.fst _ _)).prod
    ((AddMonoidHom.fst E E').comp (.snd _ _))
  let p' : (G × G') × E × E' →+ G' × E' := ((AddMonoidHom.snd G G').comp (.fst _ _)).prod
    ((AddMonoidHom.snd E E').comp (.snd _ _))
  let f : E × E' →+ (G × G') × E × E' := (-i.prodMap i').prod (.id (E × E'))
  have h₁ : pull (.fst (G × G') (E × E')) (volume (G × G')) *
      pull (.snd (G × G') (E × E')) (pull (.fst E E') x * pull (.snd E E') y) =
        pull p (pull (.fst G E) (volume G) * pull (.snd G E) x) *
          pull p' (pull (.fst G' E') (volume G') * pull (.snd G' E') y) := by
    have hv : pull (.fst (G × G') (E × E')) (volume (G × G')) =
        pull p (pull (.fst G E) (volume G)) * pull p' (pull (.fst G' E') (volume G')) := by
      rw [volume_prod, map_mul, pull_pull, pull_pull]
      exact congrArg₂ (· * ·) (pull_pull _ _ _) (pull_pull _ _ _)
    have hx : pull (.snd (G × G') (E × E')) (pull (.fst E E') x * pull (.snd E E') y) =
        pull p (pull (.snd G E) x) * pull p' (pull (.snd G' E') y) := by
      rw [map_mul, pull_pull, pull_pull, pull_pull, pull_pull]
      rfl
    rw [hv, hx, map_mul, map_mul, mul_assoc, mul_assoc, pull_pull (f := p') (g := .fst G' E')]
    congr 1
    rw [← mul_assoc, pull_volume_mul_comm, mul_assoc]
  have h₂ : ∀ w w', cut f (pull p w * pull p' w') =
      pull p (cut ((-i).prod (.id E)) w) * pull p' (cut ((-i').prod (.id E')) w') := fun w w' => by
    have e₁ : p.comp (f.comp (.inl E E')) = (-i).prod (.id E) := by
      ext <;> simp [p, f]
    have e₂ : p'.comp (f.comp (.inr E E')) = (-i').prod (.id E') := by
      ext <;> simp [p', f]
    rw [cut_prod, cut_pull_mul fun _ => by simp [p, f], cut_pull _ p', e₂,
      cut_mul_pull fun _ => by simp [p', f], cut_pull, e₁]
  have h₃ : p.comp ((AddMonoidHom.inl (G × G') (E × E')).comp (j.prodMap j')) =
      ((AddMonoidHom.inl G E).comp j).comp (.fst F F') := rfl
  have h₄ : p'.comp ((AddMonoidHom.inl (G × G') (E × E')).comp (j.prodMap j')) =
      ((AddMonoidHom.inl G' E').comp j').comp (.snd F F') := rfl
  rw [corr_apply, h₁, h₂, map_mul, pull_pull, pull_pull, h₃, h₄, corr_apply, corr_apply, pull_pull,
    pull_pull]

end FurtherTheory.OddTheory

end
