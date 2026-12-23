import Canon.Lemmas.OblomkovRozansky.RegularOperators
import Canon.Lemmas.OblomkovRozansky.SliceExactness
import Canon.MatrixFactorization.Equivariant.RegularMapsRep
import Canon.OblomkovRozansky.BorelProduct

/-!
# Chevalley–Eilenberg forms on the Borel subgroup

The Borel subgroup `B` acts on itself by right translations.  The Chevalley–Eilenberg complex of the
unipotent radical with values in the regular maps from `B` to a representation `W` is exact in
positive degrees, and the torus-invariant closed forms of degree zero are the orbit maps
`b ↦ b⁻¹ w`.

## Main definitions

* `FurtherTheory.rightTranslations`: the Borel subgroup with its right translations.
* `FurtherTheory.orbitMap`: the orbit map of a vector.

## Main results

* `FurtherTheory.exists_ce_eq`: exactness in positive degrees.
* `FurtherTheory.apply_eq_of_ce_single`: the closed forms of degree zero.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {S : BorelSpace Unit unitFunctions n 1} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup Unit n 1) W}

/-- The action on the regular maps, as a module over the functions. -/
abbrev moduleRep (S : BorelSpace Unit unitFunctions n 1)
    (ρ : Representation ℂ (EquivGroup Unit n 1) W) :
    Representation ℂ (EquivGroup Unit n 1) (S.regularModule W) :=
  regularMapsRep S ρ

theorem isRationalRep_moduleRep (hρ : IsRationalRep unitFunctions ρ) :
    IsRationalRep unitFunctions (moduleRep S ρ) :=
  isRationalRep_regularMapsRep S hρ

/-- The infinitesimal action on regular maps. -/
theorem coe_rootLie_moduleRep (hρ : IsRationalRep unitFunctions ρ) (a : Root n 1)
    (f : S.regularModule W) :
    (rootLie (isRationalRep_moduleRep (S := S) hρ) a f).1 = S.lie ρ a f.1 := by
  rw [rootLie_eq]
  exact ((curveDeriv_linearMap ((S.regularModule W).restrictScalars ℂ).subtype
    (orbit_mem_regularMaps (isRationalRep_moduleRep hρ) a f)).symm : _)

/-- The differential of the forms with values in the regular maps is that of the cochains. -/
theorem coe_ceMap_moduleRep (hρ : IsRationalRep unitFunctions ρ)
    (x : Finset (Root n 1) → S.regularModule W) (T : Finset (Root n 1)) (z : S.Point) :
    (ceMap (isRationalRep_moduleRep (S := S) hρ) x T).1 z = S.ce ρ (fun U => (x U).1) T z := by
  classical
  rw [ceMap_eq, LinearMap.sum_apply, Finset.sum_apply, BorelSpace.ce, BorelSpace.ceOn]
  simp only [Finset.mem_univ, Finset.filter_true, Finset.sum_apply, Submodule.coe_sum,
    LinearMap.sub_apply, Pi.sub_apply, Submodule.coe_sub, LinearMap.sum_apply,
    BorelSpace.bracketForm, formsExt_apply, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · show ((if a ∈ T then _ • rootLie (isRationalRep_moduleRep (S := S) hρ) a (x (T.erase a))
      else 0 : S.regularModule W) : S.Point → W) z = if a ∈ T then _ else 0
    split_ifs
    · exact congrArg (Forms.shuffle {a} (T.erase a) • ·)
        (congrFun (coe_rootLie_moduleRep hρ a (x (T.erase a))) z)
    · rfl
  · simp only [formsExt, formsInt, LinearMap.coe_mk, AddHom.coe_mk, Forms.int]
    split_ifs <;> simp

/-- The differential raises the degree by one. -/
theorem ce_eq_zero_of_card (hρ : IsRationalRep unitFunctions ρ)
    {x : Finset (Root n 1) → S.Point → W} (hx : x ∈ S.cochains W) {T : Finset (Root n 1)}
    (h : ∀ U, U.card + 1 = T.card → x U = 0) : S.ce ρ x T = 0 := funext fun z =>
  (coe_ceMap_moduleRep hρ (fun U => ⟨x U, hx U⟩) T z).symm.trans (congrFun (congrArg Subtype.val
    (ceMap_eq_zero_of_card (isRationalRep_moduleRep (S := S) hρ) fun U hU => Subtype.ext (h U hU)))
    z)

/-- The part of one degree of a form. -/
def degreePart (Z W : Type) [AddCommGroup W] [Module ℂ W] (k : ℕ) :
    Module.End ℂ (Finset (Root n 1) → Z → W) :=
  LinearMap.pi fun V => if V.card = k then LinearMap.proj V else 0

theorem degreePart_apply {Z W : Type} [AddCommGroup W] [Module ℂ W] (k : ℕ)
    (w : Finset (Root n 1) → Z → W) (V : Finset (Root n 1)) :
    degreePart Z W k w V = if V.card = k then w V else 0 := by
  rw [degreePart, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem degreePart_degreePart {Z W : Type} [AddCommGroup W] [Module ℂ W] (k : ℕ)
    (w : Finset (Root n 1) → Z → W) :
    degreePart Z W k (degreePart Z W k w) = degreePart Z W k w := by
  funext V
  rw [degreePart_apply, degreePart_apply]
  split_ifs <;> rfl

theorem degreePart_mem_cochains {x : Finset (Root n 1) → S.Point → W} (hx : x ∈ S.cochains W)
    (k : ℕ) : degreePart S.Point W k x ∈ S.cochains W := fun V => by
  rw [degreePart_apply]
  split_ifs
  exacts [hx V, Submodule.zero_mem _]

/-- The differential carries the part of degree `k` to that of degree `k + 1`. -/
theorem ce_degreePart (hρ : IsRationalRep unitFunctions ρ)
    {x : Finset (Root n 1) → S.Point → W} (hx : x ∈ S.cochains W) (k : ℕ) :
    S.ce ρ (degreePart S.Point W k x) = degreePart S.Point W (k + 1) (S.ce ρ x) := by
  have hx' := degreePart_mem_cochains hx k
  funext T
  rw [degreePart_apply]
  split_ifs with hT
  · have h := ce_eq_zero_of_card (T := T) hρ (sub_mem hx hx') fun U hU => by
      rw [Pi.sub_apply, degreePart_apply, if_pos (by omega), sub_self]
    have e := ceOn_add (K := Finset.univ) hρ (sub_mem hx hx') hx'
    rw [sub_add_cancel] at e
    exact ((congrFun e T).trans (congrArg (· + _) h)).trans (zero_add _) |>.symm
  · exact ce_eq_zero_of_card hρ hx' fun U hU => by rw [degreePart_apply, if_neg (by omega)]

/-- The infinitesimal action on regular maps is a derivation over the functions. -/
theorem rootLie_smul_moduleRep (hρ : IsRationalRep unitFunctions ρ) (a : Root n 1) (f : S.ring)
    (w : S.regularModule W) :
    rootLie (isRationalRep_moduleRep (S := S) hρ) a (f • w : S.regularModule W) =
      (translationDerivation a f • w : S.regularModule W) +
        (f • rootLie (isRationalRep_moduleRep (S := S) hρ) a w : S.regularModule W) :=
  Subtype.ext ((coe_rootLie_moduleRep hρ a _).trans ((BorelSpace.lie_bilinear
    isRationalRep_trivial hρ (LinearMap.lsmul ℂ W) (fun h c w => map_smul (ρ h) c w) a
    (regularMaps_complex.2 f.2) w.2).trans (congrArg _ (funext fun z => congrArg (f.1 z • ·)
      (congrFun (coe_rootLie_moduleRep hρ a w).symm z)))))

/-! ### The Borel subgroup -/

/-- The right translation of an element of the Borel subgroup. -/
def rightTranslate (h : EquivGroup Unit n 1) (b : borelSubgroup n) : borelSubgroup n :=
  b * (h.2.1 0)⁻¹

variable (n) in
/-- The Borel subgroup with its right translations `c b = b c⁻¹`. -/
def rightTranslations : BorelSpace Unit unitFunctions n 1 where
  Point := borelSubgroup n
  action :=
    { smul := rightTranslate
      one_smul := fun b => by
        show b * 1⁻¹ = b
        simp
      mul_smul := fun g h b => by
        show b * (g.2.1 0 * h.2.1 0)⁻¹ = b * (h.2.1 0)⁻¹ * (g.2.1 0)⁻¹
        simp [mul_assoc] }
  ring := borelRing n
  variety := isCoordinateRing_borel
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul _ ha := comp_mul_mem (f := fun q : EquivGroup Unit n 1 × borelSubgroup n => q.2)
    (g := fun q => (q.1.2.1 0)⁻¹) (fun _ hb => snd_mem_prodRing hb)
    (fun _ hb => comp_inv_mem (f := fun q : EquivGroup Unit n 1 × borelSubgroup n => q.1.2.1 0)
      (fun _ hc => fst_mem_prodRing (comp_copy_mem 0 hc)) hb) ha

variable (n) in
/-- The entries of an element, as functions. -/
def entryMatrix : Matrix (Fin n) (Fin n) (rightTranslations n).ring :=
  Matrix.of fun i j => ⟨fun b : borelSubgroup n => (b : GL (Fin n) ℂ).val i j,
    entry_mem_borelRing i j⟩

variable (n) in
/-- The entries of the inverse of an element, as functions. -/
def inverseMatrix : Matrix (Fin n) (Fin n) (rightTranslations n).ring :=
  Matrix.of fun i j => ⟨fun b : borelSubgroup n => ((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val i j,
    comp_inv_mem (f := fun b : borelSubgroup n => b) (fun _ h => h) (entry_mem_borelRing i j)⟩

theorem entryMatrix_mul_inverseMatrix : entryMatrix n * inverseMatrix n = 1 := by
  ext i j : 2
  funext b
  let ev : (rightTranslations n).ring →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ : (rightTranslations n).Point => ℂ) b).comp
      (rightTranslations n).ring.val
  have h₁ : ev.mapMatrix (entryMatrix n * inverseMatrix n) = 1 := by
    rw [map_mul]
    exact Units.mul_inv (b : borelSubgroup n).1
  exact (congrFun₂ h₁ i j).trans (congrFun₂ (map_one ev.mapMatrix) i j).symm

theorem entryMatrix_blockTriangular : (entryMatrix n).BlockTriangular id := fun _ _ h =>
  Subtype.ext (funext fun b : borelSubgroup n => b.2 h)

/-- The derivative of the entries along a root. -/
theorem map_entryMatrix (a : Root n 1) : (entryMatrix n).map (translationDerivation a) =
    entryMatrix n * Matrix.single a.row a.col 1 := by
  ext r c : 2
  have h (b : borelSubgroup n) : ((entryMatrix n * Matrix.single a.row a.col 1 :
      Matrix (Fin n) (Fin n) (rightTranslations n).ring) r c).1 b =
      if c = a.col then b.1.val r a.row else 0 := by
    by_cases hc : c = a.col
    · subst hc
      rw [Matrix.mul_single_apply_same, mul_one, if_pos rfl]
      rfl
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc, if_neg hc]
      rfl
  show curveDeriv (fun t (b : borelSubgroup n) =>
    ((b * ((rootSubgroup (G := Unit) a t)⁻¹.2.1 0)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val r c) = _
  refine curveDeriv_quadratic (fun b : borelSubgroup n => (b : GL (Fin n) ℂ).val r c) _ 0
    fun t => funext fun b => ?_
  have hroot : ((rootSubgroup (G := Unit) a t)⁻¹.2.1 0)⁻¹ =
      borelTransvection a.row a.col a.row_lt_col t := by
    rw [Subsingleton.elim (0 : Fin 1) a.copy]
    simp [rootSubgroup]
  rw [hroot]
  show ((b : borelSubgroup n).1.val *
    (borelTransvection a.row a.col a.row_lt_col t : GL (Fin n) ℂ).val) r c = _
  rw [coe_borelTransvection]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg (_ + t * ·) (h b).symm) (mul_zero (t * t)).symm)
  by_cases hc : c = a.col
  · subst hc
    simp [mul_transvection_apply_same]
  · simp [mul_transvection_apply_of_ne, hc]

/-- The functions on the Borel subgroup that its unipotent radical fixes, with the entries, generate
all functions. -/
theorem adjoin_entryMatrix :
    Algebra.adjoin ℂ ({f : (rightTranslations n).ring | ∀ a, translationDerivation a f = 0} ∪
      Set.range fun p : Fin n × Fin n => entryMatrix n p.1 p.2) = ⊤ := by
  refine top_le_iff.1 ((Algebra.adjoin_adjoin_coe_preimage (R := ℂ) (A := borelSubgroup n → ℂ)
    (s := Set.range (fun (p : Fin n × Fin n) b => (b : GL (Fin n) ℂ).val p.1 p.2) ∪
      Set.range fun (i : Fin n) b => ((b : GL (Fin n) ℂ).val i i)⁻¹)).symm.le.trans
    (Algebra.adjoin_mono ?_))
  rintro ⟨f, -⟩ (⟨p, rfl⟩ | ⟨i, rfl⟩)
  · exact Or.inr ⟨p, rfl⟩
  · refine Or.inl fun a => translationDerivation_eq_zero fun t (b : borelSubgroup n) => ?_
    show ((b * ((rootSubgroup (G := Unit) a t).2.1 0)⁻¹ : borelSubgroup n).1.val i i)⁻¹ =
      (b.1.val i i)⁻¹
    have h : ((rootSubgroup (G := Unit) a t).2.1 0)⁻¹ =
        borelTransvection a.row a.col a.row_lt_col (-t) := by
      refine (congrArg (fun g : EquivGroup Unit n 1 => g.2.1 0) (rootSubgroup_inv a t)).trans ?_
      rw [Subsingleton.elim (0 : Fin 1) a.copy]
      simp [rootSubgroup]
    have hi : ¬(a.row = i ∧ a.col = i) := fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
    rw [borel_diag_mul, h, coe_borelTransvection]
    simp [transvection, hi]

/-- **The forms of positive degree on the Borel subgroup with values in a representation are
exact.** -/
theorem exists_ce_eq (hρ : IsRationalRep unitFunctions ρ)
    {x : Finset (Root n 1) → (rightTranslations n).Point → W}
    (hx : x ∈ (rightTranslations n).cochains W) (hx₀ : x ∅ = 0)
    (hce : (rightTranslations n).ce ρ x = 0) :
    ∃ y ∈ (rightTranslations n).cochains W, (rightTranslations n).ce ρ y = x := by
  let x' : Finset (Root n 1) → (rightTranslations n).regularModule W := fun T => ⟨x T, hx T⟩
  obtain ⟨y, hy⟩ := exists_ceMap_eq_of_slice (W := (rightTranslations n).regularModule W)
    (A := (rightTranslations n).ring) (D := translationDerivation)
    (hρ := isRationalRep_moduleRep (S := rightTranslations n) hρ)
    (Matrix.isUnit_det_of_right_inverse entryMatrix_mul_inverseMatrix) entryMatrix_blockTriangular
    map_entryMatrix (S := {f | ∀ a, translationDerivation a f = 0}) (fun a f hf => hf a)
    adjoin_entryMatrix (rootLie_smul_moduleRep hρ) (x := x') (Subtype.ext hx₀)
    (funext fun T => Subtype.ext (funext fun z =>
      (coe_ceMap_moduleRep hρ _ T z).trans (congrFun (congrFun hce T) z)))
  exact ⟨fun T => (y T).1, fun T => (y T).2, funext fun T => funext fun z =>
    (coe_ceMap_moduleRep hρ y T z).symm.trans (by rw [hy])⟩

/-- A form of degree zero that the infinitesimal action kills is closed. -/
theorem ce_single_eq_zero {f : S.Point → W} (hlie : ∀ a, S.lie ρ a f = 0) :
    S.ce ρ (Forms.single ∅ f) = 0 := by
  have hf : ∀ a, S.lieForm ρ a (Forms.single ∅ f) = 0 := fun a => by
    funext T
    by_cases h : T = ∅
    · subst h
      rw [lieForm, Forms.single_apply_self, hlie]
      rfl
    · rw [lieForm, Forms.single_apply_ne h]
      exact lie_zero _
  have hb : ∀ a, S.bracketForm a (Forms.single ∅ f) = 0 := fun a => by
    rw [bracketForm]
    exact Finset.sum_eq_zero fun j _ => by simp [Forms.int_single, Forms.ext]
  rw [ce, ceOn]
  exact Finset.sum_eq_zero fun a _ => by simp [hf a, hb a, Forms.ext]

/-- The differential of a form of degree zero. -/
theorem ce_single_apply_singleton (f : S.Point → W) (a : Root n 1) :
    S.ce ρ (Forms.single ∅ f) {a} = S.lie ρ a f := by
  classical
  funext z
  simp only [ce, ceOn, Finset.mem_univ, Finset.filter_true, Finset.sum_apply, Pi.sub_apply,
    bracketForm, Forms.int_single, Finset.notMem_empty, if_false]
  rw [Finset.sum_eq_single a]
  · simp [Forms.ext_apply, lieForm, Forms.single_apply_self, Forms.shuffle]
  · intro b _ hb
    simp [Forms.ext_apply, hb]
  · simp

/-- The infinitesimal action kills a closed form of degree zero. -/
theorem lie_eq_zero_of_ce_single {f : S.Point → W} (hce : S.ce ρ (Forms.single ∅ f) = 0)
    (a : Root n 1) : S.lie ρ a f = 0 :=
  (ce_single_apply_singleton f a).symm.trans (congrFun hce {a})

/-- A closed form of degree zero on the Borel subgroup that the torus fixes is an orbit map. -/
theorem apply_eq_of_ce_single (hρ : IsRationalRep unitFunctions ρ)
    {f : borelSubgroup n → W} (hf : f ∈ regularMaps (borelRing n) W)
    (hce : (rightTranslations n).ce ρ (Forms.single ∅ f) = 0)
    (ht : ∀ c b, ρ (borelIncl Unit n (borelDiag c)) (f (b * borelDiag c)) = f b)
    (b : borelSubgroup n) : f b = ρ (borelIncl Unit n b⁻¹) (f 1) := by
  let f' : (rightTranslations n).regularModule W := ⟨f, hf⟩
  have hrep (c b : borelSubgroup n) :
      (moduleRep (rightTranslations n) ρ (borelIncl Unit n c) f').1 b =
        ρ (borelIncl Unit n c) (f (b * c)) :=
    congrArg (fun d => ρ (borelIncl Unit n c) (f (b * d))) (inv_inv c)
  have h := rep_eq_self_of_rootLie_eq_zero (isRationalRep_moduleRep (S := rightTranslations n) hρ)
    (w := f') (fun a => Subtype.ext ((coe_rootLie_moduleRep hρ a f').trans
      (lie_eq_zero_of_ce_single hce a)))
    (fun c => Subtype.ext (funext fun b => (hrep (borelDiag c) b).trans (ht c b))) b⁻¹
  have e := (hrep b⁻¹ b).symm.trans (congrFun (congrArg Subtype.val h) b)
  rw [mul_inv_cancel] at e
  exact e.symm

/-! ### Orbit maps -/

/-- The orbit map of a vector. -/
def orbitMap (ρ : Representation ℂ (EquivGroup Unit n 1) W) (w : W) (b : borelSubgroup n) : W :=
  ρ (borelIncl Unit n b⁻¹) w

/-- The orbit maps as forms of degree zero. -/
def orbitForm (ρ : Representation ℂ (EquivGroup Unit n 1) W) :
    W →ₗ[ℂ] (Finset (Root n 1) → borelSubgroup n → W) where
  toFun w := Forms.single ∅ (orbitMap ρ w)
  map_add' v w := funext fun V => funext fun b => by
    by_cases hV : V = ∅ <;> simp [Forms.single, hV, orbitMap]
  map_smul' c w := funext fun V => funext fun b => by
    by_cases hV : V = ∅ <;> simp [Forms.single, hV, orbitMap]

theorem orbitForm_apply_of_ne {V : Finset (Root n 1)} (hV : V ≠ ∅) (w : W) :
    orbitForm ρ w V = 0 :=
  Forms.single_apply_ne hV _

theorem orbitMap_mem_regularMaps (hρ : IsRationalRep unitFunctions ρ) (w : W) :
    orbitMap ρ w ∈ regularMaps (borelRing n) W :=
  comp_mem_regularMaps (fun b : borelSubgroup n => borelIncl Unit n b⁻¹)
    (fun _ ha => comp_inv_mem (fun _ h => h) (comp_borelIncl_mem ha)) (hρ w)

/-- The Borel subgroup fixes the orbit maps. -/
theorem mapRep_orbitMap (w : W) (c : borelSubgroup n) :
    (rightTranslations n).mapRep ρ (borelIncl Unit n c) (orbitMap ρ w) = orbitMap ρ w := by
  refine funext fun b : borelSubgroup n => ?_
  show ρ (borelIncl Unit n c) (ρ (borelIncl Unit n (b * (c⁻¹)⁻¹)⁻¹) w) = ρ (borelIncl Unit n b⁻¹) w
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_inv, _root_.mul_inv_rev,
    mul_inv_cancel_left]

/-- The orbit maps are closed. -/
theorem ce_single_orbitMap (w : W) :
    (rightTranslations n).ce ρ (Forms.single ∅ (orbitMap ρ w)) = 0 := by
  have hlie : ∀ a, (rightTranslations n).lie ρ a (orbitMap ρ w) = 0 := fun a => by
    refine (congrArg curveDeriv (funext fun t => ?_)).trans (curveDeriv_const (orbitMap ρ w))
    have h : rootSubgroup a t =
        borelIncl Unit n (borelTransvection a.row a.col a.row_lt_col t) := by
      refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
      rw [Subsingleton.elim k a.copy]
      simp [rootSubgroup, borelIncl]
    rw [h]
    exact mapRep_orbitMap w _
  exact ce_single_eq_zero hlie

end FurtherTheory
