/-
Scalar classes of complexes whose terms are sums of a triangular family.
-/
import Canon.Lemmas.FoamCategories.Invariance.Multiplicity
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Complexes of sums of a triangular family

A class of a complex at a degree and a level is a member of the triangular family in that degree
that the differential sees only through maps to other levels.  Cancelling the invertible
components of the differential one after the other leaves an idempotent homotopic to the identity
all members of which are classes.  A class in the lowest remaining degree and one in the highest
give a map of the complex to a shift of it that is not null-homotopic.

## Main results

* `FoamCat.HasScalarClass`: classes.
* `FoamCat.exists_minimal_idempotent`: the cancellation.
* `FoamCat.exists_hom_not_homotopic_zero`: the map between extreme classes.
* `FoamCat.nonempty_homotopyEquiv_of_idempotent`: a single remaining member.
-/

open CategoryTheory Limits HomologicalComplex

universe w v u

noncomputable section

namespace FoamCat

variable {k : Type w} [Field k] {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
  {Y : ℤ → V}

/-- The complex `K` has a class at the degree `i` and the level `t`: a member of level `t` splits
off its term of degree `i`, and the differential out of it and into it has no component at the
level `t`. -/
def HasScalarClass (Y : ℤ → V) (K : CochainComplex V ℤ) (i t : ℤ) : Prop :=
  ∃ (z : Y t ⟶ K.X i) (φ : K.X i ⟶ Y t), z ≫ φ = 𝟙 (Y t) ∧
    (∀ j (ψ : K.X j ⟶ Y t), z ≫ K.d i j ≫ ψ = 0) ∧
    ∀ j (χ : Y t ⟶ K.X j), χ ≫ K.d j i ≫ φ = 0

omit [Linear k V] in
/-- The component at a class of a null-homotopic map vanishes. -/
theorem comp_eq_zero_of_homotopy {K : CochainComplex V ℤ} {i t : ℤ} {z : Y t ⟶ K.X i}
    {φ : K.X i ⟶ Y t} (hout : ∀ j (ψ : K.X j ⟶ Y t), z ≫ K.d i j ≫ ψ = 0)
    (hin : ∀ j (χ : Y t ⟶ K.X j), χ ≫ K.d j i ≫ φ = 0) {f : K ⟶ K} (H : Homotopy f 0) :
    z ≫ f.f i ≫ φ = 0 := by
  rw [H.comm i, HomologicalComplex.zero_f, add_zero,
    dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [hout, ← Category.assoc z, hin, add_zero]

omit [Linear k V] in
/-- **A map from a lowest class to a highest one.**  If an idempotent homotopic to the identity
vanishes below the degree `i₀` of one class and above the degree `i₀ + r` of another, a full
functor `G` that identifies their members gives a map to the image shifted by `r` that is not
null-homotopic. -/
theorem exists_hom_not_homotopic_zero {K : CochainComplex V ℤ} (G : V ⥤ V) [G.Additive] [G.Full]
    {P : K ⟶ K} (hP : Homotopy P (𝟙 K)) {i₀ r a c : ℤ} (ha : HasScalarClass Y K i₀ a)
    (hc : HasScalarClass Y K (i₀ + r) c) (hP₀ : ∀ j, j < i₀ → P.f j = 0)
    (hP₁ : ∀ j, i₀ + r < j → P.f j = 0) (e : Y a ≅ G.obj (Y c)) (h0 : 𝟙 (Y a) ≠ 0) :
    ∃ f : K ⟶ (shiftFunctor (CochainComplex V ℤ) r).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K), IsEmpty (Homotopy f 0) := by
  obtain ⟨z, φ, hzφ, hout, hin⟩ := ha
  obtain ⟨z', φ', hzφ', hout', hin'⟩ := hc
  have hfix : ∀ {i t : ℤ} {z : Y t ⟶ K.X i} {φ : K.X i ⟶ Y t}, z ≫ φ = 𝟙 (Y t) →
      (∀ j (ψ : K.X j ⟶ Y t), z ≫ K.d i j ≫ ψ = 0) →
      (∀ j (χ : Y t ⟶ K.X j), χ ≫ K.d j i ≫ φ = 0) → z ≫ P.f i ≫ φ = 𝟙 (Y t) := by
    intro i t z φ h₁ h₂ h₃
    have := comp_eq_zero_of_homotopy h₂ h₃ (Homotopy.equivSubZero hP)
    simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.id_comp, h₁, sub_eq_zero] at this
    exact this
  let w : K.X i₀ ⟶ G.obj (K.X (i₀ + r)) := (P.f i₀ ≫ φ) ≫ e.hom ≫ G.map (z' ≫ P.f (i₀ + r))
  let fz : ∀ j, K.X j ⟶ G.obj (K.X (j + r)) := fun j => if h : j = i₀ then
    eqToHom (congrArg K.X h) ≫ w ≫ eqToHom (congrArg (fun x => G.obj (K.X (x + r))) h.symm) else 0
  have hfz : fz i₀ = w := by simp [fz]
  have hz₀ : ∀ j, j ≠ i₀ → fz j = 0 := fun j h => dif_neg h
  have hfd : ∀ p, fz p ≫ G.map (K.d (p + r) (p + 1 + r)) = 0 := fun p => by
    by_cases h : p = i₀
    · subst h
      rw [hfz]
      simp only [w, Category.assoc, ← G.map_comp, P.comm, hP₁ (p + 1 + r) (by omega)]
      simp
    · rw [hz₀ p h, zero_comp]
  have hdf : ∀ p, K.d p (p + 1) ≫ fz (p + 1) = 0 := fun p => by
    by_cases h : p + 1 = i₀
    · subst h
      rw [hfz]
      simp only [w, Category.assoc, ← P.comm_assoc, hP₀ p (by omega), zero_comp]
    · rw [hz₀ _ h, comp_zero]
  let f : K ⟶ (shiftFunctor (CochainComplex V ℤ) r).obj
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    { f := fz
      comm' := fun p q hpq => by
        obtain rfl : p + 1 = q := hpq
        show fz p ≫ (r.negOnePow • G.map (K.d (p + r) (p + 1 + r))) = K.d p (p + 1) ≫ fz (p + 1)
        rw [Linear.comp_units_smul, hfd, hdf, smul_zero] }
  refine ⟨f, ⟨fun H => h0 ?_⟩⟩
  have hval : z ≫ fz i₀ ≫ G.map φ' ≫ e.inv = 𝟙 (Y a) := by
    simp only [hfz, w, Category.assoc]
    rw [reassoc_of% (hfix hzφ hout hin), ← G.map_comp_assoc, Category.assoc,
      hfix hzφ' hout' hin']
    simp
  let g : K.X i₀ ⟶ G.obj (K.X (i₀ - 1 + r)) := H.hom i₀ (i₀ - 1)
  let g₁ : K.X (i₀ + 1) ⟶ G.obj (K.X (i₀ + r)) := H.hom (i₀ + 1) i₀
  have hsum : fz i₀ = K.d i₀ (i₀ + 1) ≫ g₁ +
      r.negOnePow • (g ≫ G.map (K.d (i₀ - 1 + r) (i₀ + r))) := by
    have := H.comm i₀
    rw [HomologicalComplex.zero_f, add_zero,
      dNext_eq _ (show (ComplexShape.up ℤ).Rel i₀ (i₀ + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i₀ - 1) i₀ by simp)] at this
    refine this.trans (congrArg (_ + ·) ?_)
    exact Linear.comp_units_smul _ _ _
  obtain ⟨η, hη⟩ := G.map_surjective (e.inv ≫ z ≫ g)
  have hη' : z ≫ g = e.hom ≫ G.map η := by rw [hη]; simp
  rw [← hval, hsum]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hout,
    Linear.comp_units_smul, Linear.units_smul_comp]
  rw [reassoc_of% hη', ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc,
    hin' (i₀ - 1 + r) η]
  simp

variable {K : CochainComplex V ℤ} {M : ℤ → Type} [∀ j, DecidableEq (M j)] {lv : ∀ j, M j → ℤ}

variable (h : IsTriangular k Y)
include h

/-- **Cancellation of one invertible component.**  If, for an idempotent homotopic to the
identity and split into members, the differential has a non-zero scalar between the members `a`
and `b` of one level, then there is one split into the other members. -/
theorem exists_idempotent_erase {P : K ⟶ K} (hP : Homotopy P (𝟙 K)) {S : ∀ j, Finset (M j)}
    (D : ∀ j, Decomposition (S j) (fun a => Y (lv j a)) (P.f j))
    (hD : ∀ j, ∀ a ∈ S j, P.f j ≫ (D j).proj a = (D j).proj a)
    {i : ℤ} {a : M i} (ha : a ∈ S i) {b : M (i + 1)} (hb : b ∈ S (i + 1))
    (hc : h.coef ((D i).incl a ≫ K.d i (i + 1) ≫ (D (i + 1)).proj b) ≠ 0) :
    ∃ (P' : K ⟶ K) (_ : Homotopy P' (𝟙 K)) (S' : ∀ j, Finset (M j))
      (D' : ∀ j, Decomposition (S' j) (fun a => Y (lv j a)) (P'.f j)),
      (∀ j, ∀ x ∈ S' j, P'.f j ≫ (D' j).proj x = (D' j).proj x) ∧ (∀ j, S' j ⊆ S j) ∧
      a ∉ S' i ∧ ∀ j, ∀ x ∈ S j, lv j x ≠ lv i a → x ∈ S' j := by
  classical
  have he : lv i a = lv (i + 1) b := by
    by_contra hne
    exact hc (h.coef_eq_zero (Or.inl hne) _)
  set c := h.coef ((D i).incl a ≫ K.d i (i + 1) ≫ (D (i + 1)).proj b) with hcdef
  let u : Y (lv i a) ⟶ K.X i := (D i).incl a
  let v : K.X (i + 1) ⟶ Y (lv i a) :=
    c⁻¹ • ((D (i + 1)).proj b ≫ eqToHom (congrArg Y he.symm))
  have hudv : u ≫ K.d i (i + 1) ≫ v = 𝟙 _ := by
    simp only [u, v, Linear.comp_smul, ← Category.assoc]
    rw [Category.assoc ((D i).incl a),
      h.eq_coef_smul he ((D i).incl a ≫ K.d i (i + 1) ≫ (D (i + 1)).proj b), ← hcdef,
      Linear.smul_comp, eqToHom_trans, eqToHom_refl, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hprojb : (D (i + 1)).proj b = c • (v ≫ eqToHom (congrArg Y he)) := by
    simp only [v, Linear.smul_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hPv : P.f (i + 1) ≫ v = v := by
    simp only [v, Linear.comp_smul, ← Category.assoc, hD _ b hb]
  have huP : u ≫ P.f i = u := (D i).incl_comp ha
  -- the homotopy
  let hh : ∀ p q, K.X p ⟶ K.X q := fun p q =>
    if e : p = i + 1 ∧ q = i then
      eqToHom (congrArg K.X e.1) ≫ (-(v ≫ u)) ≫ eqToHom (congrArg K.X e.2.symm)
    else 0
  have hh0 : ∀ p q, ¬ (ComplexShape.up ℤ).Rel q p → hh p q = 0 := fun p q hpq => by
    refine dif_neg fun e => hpq ?_
    rw [e.1, e.2]
    rfl
  let N : K ⟶ K := Homotopy.nullHomotopicMap hh
  let P' : K ⟶ K := P + N
  have hN : ∀ j, N.f j = K.d j (j + 1) ≫ hh (j + 1) j + hh j (j - 1) ≫ K.d (j - 1) j := fun j =>
    Homotopy.nullHomotopicMap_f (show (ComplexShape.up ℤ).Rel (j - 1) j by simp)
      (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) hh
  have hNne : ∀ j, j ≠ i → j ≠ i + 1 → N.f j = 0 := fun j h₁ h₂ => by
    rw [hN, show hh (j + 1) j = 0 from dif_neg fun e => h₁ e.2,
      show hh j (j - 1) = 0 from dif_neg fun e => h₂ e.1, comp_zero, zero_comp, add_zero]
  have hNi : N.f i = -(K.d i (i + 1) ≫ v ≫ u) := by
    rw [hN, show hh i (i - 1) = 0 from dif_neg fun e => by omega, zero_comp, add_zero,
      show hh (i + 1) i = -(v ≫ u) by simp [hh]]
    simp
  have hNi₁ : N.f (i + 1) = -(v ≫ u ≫ K.d i (i + 1)) := by
    have key : ∀ q (_ : q = i) , hh (i + 1) q ≫ K.d q (i + 1) = -(v ≫ u ≫ K.d i (i + 1)) := by
      rintro q rfl
      simp [hh]
    rw [hN, show hh (i + 1 + 1) (i + 1) = 0 from dif_neg fun e => by omega, comp_zero, zero_add,
      key _ (by omega)]
  have hPN : ∀ j, P.f j ≫ N.f j = N.f j := fun j => by
    by_cases h₁ : j = i
    · subst h₁
      rw [hNi, Preadditive.comp_neg, ← Category.assoc, P.comm, Category.assoc,
        ← Category.assoc (P.f (j + 1)), hPv]
    · by_cases h₂ : j = i + 1
      · subst h₂
        rw [hNi₁, Preadditive.comp_neg, ← Category.assoc, hPv]
      · rw [hNne j h₁ h₂, comp_zero]
  have hNP : ∀ j, N.f j ≫ P.f j = N.f j := fun j => by
    by_cases h₁ : j = i
    · subst h₁
      rw [hNi, Preadditive.neg_comp, Category.assoc, Category.assoc, huP]
    · by_cases h₂ : j = i + 1
      · subst h₂
        rw [hNi₁, Preadditive.neg_comp, Category.assoc, Category.assoc, ← P.comm,
          ← Category.assoc u, huP]
      · rw [hNne j h₁ h₂, zero_comp]
  have hNN : ∀ j, N.f j ≫ N.f j = -N.f j := fun j => by
    by_cases h₁ : j = i
    · subst h₁
      rw [hNi]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc]
      rw [reassoc_of% hudv]
    · by_cases h₂ : j = i + 1
      · subst h₂
        rw [hNi₁]
        simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc]
        rw [reassoc_of% hudv]
      · rw [hNne j h₁ h₂, comp_zero, neg_zero]
  have hPP : ∀ j, P.f j ≫ P.f j = P.f j := fun j => by
    conv_lhs => rw [← (D j).sum_proj_incl]
    rw [Preadditive.sum_comp]
    refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) (D j).sum_proj_incl
    rw [Category.assoc, (D j).sum_proj_incl, (D j).incl_comp hx]
  have hP'P' : ∀ j, P'.f j ≫ P'.f j = P'.f j := fun j => by
    simp only [P', HomologicalComplex.add_f_apply, Preadditive.add_comp, Preadditive.comp_add,
      hPP, hPN, hNP, hNN]
    abel
  have hP'Q : ∀ j, P.f j ≫ P'.f j = P'.f j := fun j => by
    simp only [P', HomologicalComplex.add_f_apply, Preadditive.comp_add, hPP, hPN]
  -- the members that stay
  let S' : ∀ j, Finset (M j) :=
    Function.update (Function.update S i ((S i).erase a)) (i + 1) ((S (i + 1)).erase b)
  have hS'i : S' i = (S i).erase a := by
    simp only [S']
    rw [Function.update_of_ne (by omega), Function.update_self]
  have hS'i₁ : S' (i + 1) = (S (i + 1)).erase b := Function.update_self _ _ _
  have hS'ne : ∀ j, j ≠ i → j ≠ i + 1 → S' j = S j := fun j h₁ h₂ => by
    simp only [S']
    rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
  have hsub : ∀ j, S' j ⊆ S j := fun j => by
    by_cases h₁ : j = i
    · subst h₁
      rw [hS'i]
      exact Finset.erase_subset _ _
    · by_cases h₂ : j = i + 1
      · subst h₂
        rw [hS'i₁]
        exact Finset.erase_subset _ _
      · rw [hS'ne j h₁ h₂]
  have hNdelta : ∀ j, ∀ x ∈ S' j, ∀ y ∈ S' j, (D j).incl x ≫ N.f j ≫ (D j).proj y = 0 :=
    fun j x hx y hy => by
    by_cases h₁ : j = i
    · subst h₁
      rw [hS'i] at hy
      obtain ⟨hya, hyS⟩ := Finset.mem_erase.1 hy
      rw [hNi]
      simp only [u, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]
      rw [(D j).incl_proj_of_ne a ha y hyS (Ne.symm hya)]
      simp
    · by_cases h₂ : j = i + 1
      · subst h₂
        rw [hS'i₁] at hx
        obtain ⟨hxb, hxS⟩ := Finset.mem_erase.1 hx
        rw [hNi₁]
        simp only [v, Preadditive.neg_comp, Preadditive.comp_neg, Linear.smul_comp,
          Linear.comp_smul, Category.assoc]
        rw [reassoc_of% ((D (i + 1)).incl_proj_of_ne x hxS b hb hxb)]
        simp
      · rw [hNne j h₁ h₂, zero_comp, comp_zero]
  have hgone : ∀ j, ∑ x ∈ S' j, (P'.f j ≫ (D j).proj x) ≫ (D j).incl x ≫ P'.f j = P'.f j :=
    fun j => by
    have hall : ∑ x ∈ S j, (P'.f j ≫ (D j).proj x) ≫ (D j).incl x ≫ P'.f j = P'.f j := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc ((D j).proj _), ← Preadditive.sum_comp, (D j).sum_proj_incl,
        hP'Q, hP'P']
    refine Eq.trans (Finset.sum_subset (hsub j) fun x hx hxS' => ?_) hall
    by_cases h₁ : j = i
    · subst h₁
      obtain rfl : x = a := by
        by_contra hne
        exact hxS' (hS'i ▸ Finset.mem_erase.2 ⟨hne, hx⟩)
      have : u ≫ P'.f j = 0 := by
        simp only [P', HomologicalComplex.add_f_apply, Preadditive.comp_add, huP, hNi,
          Preadditive.comp_neg, reassoc_of% hudv, add_neg_cancel]
      rw [this, comp_zero]
    · by_cases h₂ : j = i + 1
      · subst h₂
        obtain rfl : x = b := by
          by_contra hne
          exact hxS' (hS'i₁ ▸ Finset.mem_erase.2 ⟨hne, hx⟩)
        have : P'.f (i + 1) ≫ v = 0 := by
          simp only [P', HomologicalComplex.add_f_apply, Preadditive.add_comp, hPv, hNi₁,
            Preadditive.neg_comp, Category.assoc, hudv, Category.comp_id, add_neg_cancel]
        rw [hprojb]
        simp [Linear.comp_smul, ← Category.assoc, this]
      · exact absurd (hS'ne j h₁ h₂ ▸ hx) hxS'
  refine ⟨P', ((hP.add (Homotopy.nullHomotopy hh hh0)).trans (Homotopy.ofEq (add_zero _))), S',
    fun j =>
    { incl := fun x => (D j).incl x ≫ P'.f j
      proj := fun x => P'.f j ≫ (D j).proj x
      incl_proj_self := fun x hx => ?_
      incl_proj_of_ne := fun x hx y hy hxy => ?_
      sum_proj_incl := hgone j },
    fun j x _ => by rw [← Category.assoc, hP'P'], hsub, ?_, fun j x hx hlv => ?_⟩
  · rw [Category.assoc, ← Category.assoc (P'.f j), hP'P']
    simp only [P', HomologicalComplex.add_f_apply, Preadditive.add_comp, Preadditive.comp_add,
      hNdelta j x hx x hx, hD j x (hsub j hx), (D j).incl_proj_self x (hsub j hx), add_zero]
  · rw [Category.assoc, ← Category.assoc (P'.f j), hP'P']
    simp only [P', HomologicalComplex.add_f_apply, Preadditive.add_comp, Preadditive.comp_add,
      hNdelta j x hx y hy, hD j y (hsub j hy),
      (D j).incl_proj_of_ne x (hsub j hx) y (hsub j hy) hxy, add_zero]
  · rw [hS'i]
    exact Finset.notMem_erase a _
  · by_cases h₁ : j = i
    · subst h₁
      rw [hS'i]
      exact Finset.mem_erase.2 ⟨fun e => hlv (by rw [e]), hx⟩
    · by_cases h₂ : j = i + 1
      · subst h₂
        rw [hS'i₁]
        exact Finset.mem_erase.2 ⟨fun e => hlv (by rw [e, he]), hx⟩
      · rwa [hS'ne j h₁ h₂]

/-- **Cancellation.**  For a complex with terms decomposed into members, finitely many in all,
there is an idempotent homotopic to the identity, decomposed into some of the members, all of
which are classes; a member with no other one of its level stays. -/
theorem exists_minimal_idempotent [∀ j, Fintype (M j)]
    (D : ∀ j, Decomposition Finset.univ (fun a => Y (lv j a)) (𝟙 (K.X j)))
    (F : Finset ℤ) (hF : ∀ j, j ∉ F → IsEmpty (M j)) :
    ∃ (P : K ⟶ K) (_ : Homotopy P (𝟙 K)) (S : ∀ j, Finset (M j))
      (D' : ∀ j, Decomposition (S j) (fun a => Y (lv j a)) (P.f j)),
      (∀ j, ∀ x ∈ S j, P.f j ≫ (D' j).proj x = (D' j).proj x) ∧
      (∀ j, ∀ x ∈ S j, (∀ l (ψ : K.X l ⟶ Y (lv j x)), (D' j).incl x ≫ K.d j l ≫ ψ = 0) ∧
        ∀ l (χ : Y (lv j x) ⟶ K.X l), χ ≫ K.d l j ≫ (D' j).proj x = 0) ∧
      ∀ j (x : M j), (∀ j' (y : M j'), lv j' y = lv j x → j' = j) → x ∈ S j := by
  classical
  suffices H : ∀ (N : ℕ) (P : K ⟶ K) (_ : Homotopy P (𝟙 K)) (S : ∀ j, Finset (M j))
      (D : ∀ j, Decomposition (S j) (fun a => Y (lv j a)) (P.f j)),
      (∀ j, ∀ x ∈ S j, P.f j ≫ (D j).proj x = (D j).proj x) →
      (∀ j (x : M j), (∀ j' (y : M j'), lv j' y = lv j x → j' = j) → x ∈ S j) →
      ∑ j ∈ F, (S j).card ≤ N →
      ∃ (P : K ⟶ K) (_ : Homotopy P (𝟙 K)) (S : ∀ j, Finset (M j))
        (D' : ∀ j, Decomposition (S j) (fun a => Y (lv j a)) (P.f j)),
        (∀ j, ∀ x ∈ S j, P.f j ≫ (D' j).proj x = (D' j).proj x) ∧
        (∀ j, ∀ x ∈ S j, (∀ l (ψ : K.X l ⟶ Y (lv j x)), (D' j).incl x ≫ K.d j l ≫ ψ = 0) ∧
        ∀ l (χ : Y (lv j x) ⟶ K.X l), χ ≫ K.d l j ≫ (D' j).proj x = 0) ∧
        ∀ j (x : M j), (∀ j' (y : M j'), lv j' y = lv j x → j' = j) → x ∈ S j from
    H _ (𝟙 K) (Homotopy.refl _) (fun j => Finset.univ) (fun j => D j)
      (fun j x _ => Category.id_comp _) (fun j x _ => Finset.mem_univ x) le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P hP S D hD hkeep hcard
  by_cases hmin : ∀ i, ∀ a ∈ S i, ∀ b ∈ S (i + 1),
      h.coef ((D i).incl a ≫ K.d i (i + 1) ≫ (D (i + 1)).proj b) = 0
  · refine ⟨P, hP, S, D, hD, fun i a ha => ⟨fun j ψ => ?_, fun j χ => ?_⟩, hkeep⟩
    · by_cases hj : j = i + 1
      · subst hj
        have e : (D i).incl a ≫ K.d i (i + 1) ≫ ψ = ∑ b ∈ S (i + 1),
            ((D i).incl a ≫ K.d i (i + 1) ≫ (D (i + 1)).proj b) ≫ (D (i + 1)).incl b ≫ ψ := by
          simp only [Category.assoc, ← Preadditive.comp_sum]
          simp only [← Category.assoc ((D (i + 1)).proj _), ← Preadditive.sum_comp,
            (D (i + 1)).sum_proj_incl]
          rw [← Category.assoc (K.d i (i + 1)), ← P.comm, Category.assoc,
            ← Category.assoc _ (P.f i), (D i).incl_comp ha]
        rw [h.eq_coef_smul rfl ((D i).incl a ≫ K.d i (i + 1) ≫ ψ), e, h.coef_sum,
          Finset.sum_eq_zero fun b hb => by rw [h.coef_comp, hmin i a ha b hb, zero_mul],
          zero_smul]
      · rw [K.shape i j fun e => hj e.symm, zero_comp, comp_zero]
    · by_cases hj : i = j + 1
      · subst hj
        have e : χ ≫ K.d j (j + 1) ≫ (D (j + 1)).proj a = ∑ b ∈ S j,
            (χ ≫ (D j).proj b) ≫ (D j).incl b ≫ K.d j (j + 1) ≫ (D (j + 1)).proj a := by
          simp only [Category.assoc, ← Preadditive.comp_sum]
          simp only [← Category.assoc ((D j).proj _), ← Preadditive.sum_comp,
            (D j).sum_proj_incl]
          rw [← Category.assoc (P.f j), P.comm, Category.assoc, hD _ a ha]
        rw [h.eq_coef_smul rfl (χ ≫ K.d j (j + 1) ≫ (D (j + 1)).proj a), e, h.coef_sum,
          Finset.sum_eq_zero fun b hb => by rw [h.coef_comp, hmin j b hb a ha, mul_zero],
          zero_smul]
      · rw [K.shape j i fun e => hj e.symm, zero_comp, comp_zero]
  push Not at hmin
  obtain ⟨i, a, ha, b, hb, hc⟩ := hmin
  have he : lv i a = lv (i + 1) b := by
    by_contra hne
    exact hc (h.coef_eq_zero (Or.inl hne) _)
  obtain ⟨P', hP', S', D', hD', hsub, hgone, hstay⟩ := exists_idempotent_erase h hP D hD ha hb hc
  have hiF : i ∈ F := by
    by_contra hi
    exact (hF i hi).false a
  have hlt : ∑ j ∈ F, (S' j).card < ∑ j ∈ F, (S j).card :=
    Finset.sum_lt_sum (fun j _ => Finset.card_le_card (hsub j))
      ⟨i, hiF, Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hsub i)).2 ⟨a, ha, hgone⟩)⟩
  refine ih _ (lt_of_lt_of_le hlt hcard) P' hP' S' D' hD' (fun j x hx => ?_) le_rfl
  refine hstay j x (hkeep j x hx) fun e => ?_
  have h₁ := hx i a e.symm
  have h₂ := hx (i + 1) b (by rw [← he, e])
  omega

omit h [Linear k V] [∀ j, DecidableEq (M j)] in
/-- A decomposition of a zero term into non-zero members is empty. -/
theorem isEmpty_of_isZero [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (D : ∀ j, Decomposition Finset.univ (fun a => Y (lv j a)) (𝟙 (K.X j)))
    (h0 : ∀ t, 𝟙 (Y t) ≠ 0) {j : ℤ} (hj : IsZero (K.X j)) : IsEmpty (M j) :=
  ⟨fun a => h0 (lv j a) (by
    rw [← (D j).incl_proj_self a (Finset.mem_univ a), hj.eq_of_tgt ((D j).incl a) 0, zero_comp])⟩

omit h [Linear k V] in
/-- An endomorphism of one term killed by the differentials on both sides is a map of complexes. -/
theorem exists_map_single_degree {l : ℤ} (e : K.X l ⟶ K.X l) (hd : ∀ j, K.d j l ≫ e = 0)
    (hd' : ∀ j, e ≫ K.d l j = 0) : ∃ π : K ⟶ K, π.f l = e ∧ ∀ j, j ≠ l → π.f j = 0 := by
  refine ⟨{ f := fun j => if h : j = l then
              eqToHom (congrArg K.X h) ≫ e ≫ eqToHom (congrArg K.X h.symm) else 0
            comm' := fun p q hpq => ?_ }, by simp, fun j hj => dif_neg hj⟩
  by_cases hp : p = l
  · subst hp
    have hq : q ≠ p := fun e => by simp [e] at hpq
    simp [hq, hd']
  · rw [dif_neg hp, zero_comp]
    by_cases hq : q = l
    · subst hq
      simp [hd]
    · rw [dif_neg hq, comp_zero]

omit h [Linear k V] in
/-- A complex with an idempotent homotopic to the identity that is one member is homotopy
equivalent to it. -/
theorem nonempty_homotopyEquiv_of_idempotent [HasZeroObject V] {P : K ⟶ K}
    (hP : Homotopy P (𝟙 K)) {b L : ℤ} (ι : Y L ⟶ K.X b) (π : K.X b ⟶ Y L) (hιπ : ι ≫ π = 𝟙 _)
    (hπι : π ≫ ι = P.f b) (hne : ∀ j, j ≠ b → P.f j = 0) :
    Nonempty (HomotopyEquiv K ((single V (ComplexShape.up ℤ) b).obj (Y L))) := by
  have hι : ι ≫ P.f b = ι := by rw [← hπι, ← Category.assoc, hιπ, Category.id_comp]
  have hπ : P.f b ≫ π = π := by rw [← hπι, Category.assoc, hιπ, Category.comp_id]
  refine ⟨{ hom := mkHomToSingle π fun j hj => ?_
            inv := mkHomFromSingle ι fun j hj => ?_
            homotopyHomInvId := (Homotopy.ofEq ?_).trans hP
            homotopyInvHomId := Homotopy.ofEq ?_ }⟩
  · rw [← hπ, ← Category.assoc, ← P.comm, hne j (fun e => by simp [e] at hj), zero_comp, zero_comp]
  · rw [← hι, Category.assoc, P.comm, hne j (fun e => by simp [e] at hj), comp_zero, comp_zero]
  · ext j
    by_cases hj : j = b
    · subst hj
      simp [hπι]
    · rw [hne j hj, comp_f, (isZero_single_obj_X (ComplexShape.up ℤ) b (Y L) j hj).eq_of_tgt
        ((mkHomToSingle _ _).f j) 0, zero_comp]
  · refine to_single_hom_ext ?_
    simp [reassoc_of% hιπ]

end FoamCat

end
