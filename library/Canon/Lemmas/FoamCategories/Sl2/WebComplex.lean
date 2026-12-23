/-
Complexes of shifted webs, described by the foams between their summands.
-/
import Canon.FoamCategories.ComplexComposite
import Canon.Lemmas.FoamCategories.Complexes.SummandDecomposition
import Canon.Lemmas.FoamCategories.Sl2.WebHom
import Canon.Lemmas.MatrixFactorization.CancellationSingle

/-!
# Complexes of webs

A complex of 1-morphisms of foams with vanishing parameter is a web complex when its terms split
into shifted webs, the one in homological degree `p` shifted by `-p`, and its differential is
then a matrix of combinations of foams. Complexes in one and in two degrees are web complexes,
and so is the horizontal composite of two, with the pairs of summands and the Koszul sign.

## Main definitions

* `FoamCat.Sl2.IsWebComplex`: a complex of shifted webs with its matrix of foams.

## Main results

* `FoamCat.Sl2.IsWebComplex.hcomp`: the horizontal composite of two.
-/

open CategoryTheory Bicategory Limits PresentedBicategory MatrixFactorization

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x y z : Option (Labels m)} {u v : List (Rung m)} {c d : Cell m}

/-- An integral multiple of a morphism between webs. -/
theorem webHom_zsmul {t t' : ℤ} {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y}
    (n : ℤ) (hc : c ∈ cellsDeg x u v (t - t')) :
    n • (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) =
      webHom (Submodule.smul_mem _ n hc) :=
  (map_zsmul (AddMonoidHom.mk' (fun e : cellsDeg x u v (t - t') =>
    (webHom e.2 : FoamZero.web u t hu ⟶ FoamZero.web v t' hv))
      fun a b => webHom_add a.2 b.2) n ⟨c, hc⟩).symm

/-- A morphism between webs with other shifts of the same values. -/
theorem eqToHom_webHom_eqToHom {t t' s s' : ℤ} {hu : wordAct Rung.act u x = y}
    {hv : wordAct Rung.act v x = y} (ht : t = s) (ht' : t' = s')
    (hc : c ∈ cellsDeg x u v (t - t')) :
    eqToHom (congrArg (FoamZero.web u · hu) ht.symm) ≫
        (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) ≫
          eqToHom (congrArg (FoamZero.web v · hv) ht') =
      webHom (cellsDeg_of_eq hc (by rw [ht, ht'])) := by
  subst ht ht'
  simp

variable {S T : Type} [Fintype S] [Fintype T]

/-- The complex `K` is split into the webs `word s` in homological degree `deg s`, shifted by
`-deg s`, and its differential from `s` to `t` is the combination of foams `mat s t`. -/
def IsWebComplex (K : CochainComplex (FoamZero.obj m x ⟶ FoamZero.obj m y) ℤ)
    (word : S → List (Rung m)) (deg : S → ℤ) (mat : S → S → Cell m) : Prop :=
  ∃ (A : Splitting K S) (hw : ∀ s, wordAct Rung.act (word s) x = y)
    (hm : ∀ s t, mat s t ∈ cellsDeg x (word s) (word t) (-deg s - -deg t))
    (φ : ∀ s, A.obj s ≅ FoamZero.web (word s) (-deg s) (hw s)),
    A.deg = deg ∧ ∀ s t, (φ s).inv ≫ A.mat s t ≫ (φ t).hom = webHom (hm s t)

section

variable {K : CochainComplex (FoamZero.obj m x ⟶ FoamZero.obj m y) ℤ} {word : S → List (Rung m)}
  {deg : S → ℤ} {mat : S → S → Cell m}

/-- An isomorphic complex. -/
theorem IsWebComplex.of_iso (h : IsWebComplex K word deg mat)
    {L : CochainComplex (FoamZero.obj m x ⟶ FoamZero.obj m y) ℤ} (e : K ≅ L) :
    IsWebComplex L word deg mat := by
  obtain ⟨A, hw, hm, φ, hd, hmat⟩ := h
  refine ⟨A.ofComplexIso e, hw, hm, φ, hd, fun s t => (Eq.trans ?_ (hmat s t))⟩
  congr 2
  show (A.ι _ s ≫ e.hom.f _) ≫ L.d _ _ ≫ (e.inv.f _ ≫ A.π _ t) = _
  rw [Category.assoc, ← Category.assoc (L.d _ _), ← e.inv.comm, Category.assoc,
    ← Category.assoc (e.hom.f _), ← HomologicalComplex.comp_f, e.hom_inv_id,
    HomologicalComplex.id_f, Category.id_comp]
  rfl

/-- The same description with renamed summands. -/
theorem IsWebComplex.reindex (h : IsWebComplex K word deg mat) (e : T ≃ S)
    {word' : T → List (Rung m)} {deg' : T → ℤ} {mat' : T → T → Cell m}
    (hword : ∀ t, word' t = word (e t)) (hdeg : ∀ t, deg' t = deg (e t))
    (hmat : ∀ s t, mat' s t = mat (e s) (e t)) : IsWebComplex K word' deg' mat' := by
  obtain rfl : word' = word ∘ e := funext hword
  obtain rfl : deg' = deg ∘ e := funext hdeg
  obtain rfl : mat' = fun s t => mat (e s) (e t) := funext fun s => funext (hmat s)
  obtain ⟨A, hw, hm, φ, hd, h⟩ := h
  refine ⟨A.reindex e.symm,
    fun t => hw (e t), fun s t => hm (e s) (e t), fun t => φ (e t),
    funext fun t => congrFun hd (e t), fun s t => h (e s) (e t)⟩

end

/-- A web in one degree. -/
theorem isWebComplex_single [HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m y)]
    (h : wordAct Rung.act u x = y) :
    IsWebComplex ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (FoamZero.web u 0 h)) (fun _ : PUnit.{1} => u) (fun _ => 0) fun _ _ => 0 := by
  refine ⟨Splitting.single _ 0, fun _ => h, fun _ _ => zero_mem _,
    fun _ => eqToIso (congrArg (FoamZero.web u · h) neg_zero.symm), rfl, fun s t => ?_⟩
  rw [Splitting.mat_eq_zero _ (by simp [Splitting.single])]
  simp [webHom_zero]

/-- Two webs in neighbouring degrees. -/
theorem isWebComplex_double [HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m y)]
    {t₀ t₁ p q : ℤ} (hu : wordAct Rung.act u x = y) (hv : wordAct Rung.act v x = y)
    (hc : c ∈ cellsDeg x u v (t₀ - t₁)) {f : FoamZero.web u t₀ hu ⟶ FoamZero.web v t₁ hv}
    (hf : f = webHom hc) (hpq : (ComplexShape.up ℤ).Rel p q) (h₀ : t₀ = -p) (h₁ : t₁ = -q) :
    IsWebComplex (HomologicalComplex.double f hpq) (fun b : Bool => cond b v u)
      (fun b => cond b q p) fun b b' => if !b && b' then c else 0 := by
  subst h₀ h₁ hf
  refine ⟨Splitting.double _ hpq, fun b => by cases b <;> assumption, fun b b' => ?_,
    fun b => by cases b <;> exact Iso.refl _, funext fun b => by cases b <;> rfl, fun b b' => ?_⟩
  · cases b <;> cases b' <;> first | exact hc | exact zero_mem _
  · have hpq' : p + 1 = q := hpq
    cases b <;> cases b' <;>
      [rw [Splitting.mat_eq_zero _ (by simp [Splitting.double])];
       rw [Splitting.double_mat_false_true];
       rw [Splitting.mat_eq_zero _ (by simp [Splitting.double]; omega)];
       rw [Splitting.mat_eq_zero _ (by simp [Splitting.double])]]
    all_goals
      refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
      first
        | exact webHom_zero.symm
        | rfl

/-- A morphism between webs beside an identity, along the composition. -/
theorem tensorHom_webHom_id {t t' s : ℤ}
    {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y} {u' : List (Rung m)}
    {hu' : wordAct Rung.act u' y = z} (hc : c ∈ cellsDeg x u v (t - t')) :
    Splitting.tensorHom (precomposing (FoamZero.obj m x) (FoamZero.obj m y) (FoamZero.obj m z))
        (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) (𝟙 (FoamZero.web u' s hu')) =
      (webCompIso hu t hu' s).hom ≫ webHom (whisk_above_mem hc) ≫
        (webCompIso hv t' hu' s).inv :=
  (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    ((Category.comp_id _).trans (webHom_whiskerRight hc))

/-- An identity beside a morphism between webs, along the composition. -/
theorem tensorHom_id_webHom {t s s' : ℤ}
    {u' v' : List (Rung m)} {hu : wordAct Rung.act u x = y} {hu' : wordAct Rung.act u' y = z}
    {hv' : wordAct Rung.act v' y = z} (hc : c ∈ cellsDeg y u' v' (s - s')) :
    Splitting.tensorHom (precomposing (FoamZero.obj m x) (FoamZero.obj m y) (FoamZero.obj m z))
        (𝟙 (FoamZero.web u t hu))
        (webHom hc : FoamZero.web u' s hu' ⟶ FoamZero.web v' s' hv') =
      (webCompIso hu t hu' s).hom ≫ webHom (whisk_below_mem hu hc) ≫
        (webCompIso hu t hv' s').inv :=
  ((congrArg (· ≫ _) (id_whiskerRight (FoamZero.web u t hu) (FoamZero.web u' s hu'))).trans
    (Category.id_comp _)).trans (whiskerLeft_webHom hc)

/-- **The composite of two web complexes**, the second on top. -/
theorem IsWebComplex.hcomp
    {K : BoundedHomComplex (FoamZero.obj m x) (FoamZero.obj m y)}
    {L : BoundedHomComplex (FoamZero.obj m y) (FoamZero.obj m z)}
    {wordA : S → List (Rung m)} {degA : S → ℤ} {matA : S → S → Cell m}
    {wordB : T → List (Rung m)} {degB : T → ℤ} {matB : T → T → Cell m} [DecidableEq S]
    [DecidableEq T] (hA : IsWebComplex K.1 wordA degA matA)
    (hB : IsWebComplex L.1 wordB degB matB) :
    IsWebComplex (hcompComplex K L).1 (fun p : S × T => wordB p.2 ++ wordA p.1)
      (fun p => degA p.1 + degB p.2) fun p q =>
        if p.2 = q.2 then whisk ℤ (wordB p.2) [] (matA p.1 q.1)
        else if p.1 = q.1 then
          ((degA p.1).negOnePow : ℤ) • whisk ℤ [] (wordA p.1) (matB p.2 q.2)
        else 0 := by
  obtain ⟨A, hwA, hmA, φA, rfl, hA⟩ := hA
  obtain ⟨B, hwB, hmB, φB, rfl, hB⟩ := hB
  let F := precomposing (FoamZero.obj m x) (FoamZero.obj m y) (FoamZero.obj m z)
  have hF : F.Additive := precomposing_additive _ _ _
  have hF' : ∀ f, (F.obj f).Additive := precomposing_obj_additive _ _ _
  have := hasMapBifunctor_of_isBounded F K.2 L.2
  let A' := A.ofIso _ φA
  let B' := B.ofIso _ φB
  have hsum : ∀ p : S × T, -A.deg p.1 + -B.deg p.2 = -(A.deg p.1 + B.deg p.2) := fun p => by
    omega
  have hd : ∀ p q : S × T,
      (if p.2 = q.2 then whisk ℤ (wordB p.2) [] (matA p.1 q.1)
        else if p.1 = q.1 then
          ((A.deg p.1).negOnePow : ℤ) • whisk ℤ [] (wordA p.1) (matB p.2 q.2)
        else 0) ∈ cellsDeg x (wordB p.2 ++ wordA p.1) (wordB q.2 ++ wordA q.1)
          (-A.deg p.1 + -B.deg p.2 - (-A.deg q.1 + -B.deg q.2)) := by
    rintro ⟨s, b⟩ ⟨s', b'⟩
    split_ifs with h₁ h₂
    · obtain rfl : b = b' := h₁
      exact whisk_above_mem (hmA s s')
    · obtain rfl : s = s' := h₂
      exact Submodule.smul_mem _ _ (whisk_below_mem (hwA s) (hmB b b'))
    · exact zero_mem _
  refine ⟨A'.prod F B', fun p => wordAct_append_eq (hwA p.1) (hwB p.2),
    fun p q => cellsDeg_of_eq (hd p q) (by rw [hsum p, hsum q]),
    fun p => webCompIso (hwA p.1) _ (hwB p.2) _ ≪≫ eqToIso (congrArg
      (FoamZero.web (wordB p.2 ++ wordA p.1) · (wordAct_append_eq (hwA p.1) (hwB p.2))) (hsum p)),
    rfl, fun p q => ?_⟩
  refine Eq.trans ?_ (eqToHom_webHom_eqToHom (hsum p) (hsum q) (hd p q))
  have glue : ∀ {A B C D E G : FoamZero.obj m x ⟶ FoamZero.obj m z} (i : A ⟶ B) (f : C ≅ B)
      (g : C ⟶ D) (f' : D ≅ E) (j : E ⟶ G) (X : B ⟶ E), g = f.hom ≫ X ≫ f'.inv →
      (i ≫ f.inv) ≫ g ≫ f'.hom ≫ j = i ≫ X ≫ j := fun i f g f' j X h => by
    simp [h]
  refine glue _ (webCompIso (hwA p.1) _ (hwB p.2) _) _ (webCompIso (hwA q.1) _ (hwB q.2) _) _ _ ?_
  have mA : ∀ s s', A'.mat s s' = webHom (hmA s s') := fun s s' =>
    (A.ofIso_mat _ φA s s').trans (hA s s')
  have mB : ∀ b b', B'.mat b b' = webHom (hmB b b') := fun b b' =>
    (B.ofIso_mat _ φB b b').trans (hB b b')
  obtain ⟨s, b⟩ := p
  obtain ⟨s', b'⟩ := q
  refine (Splitting.mat_prod F A' B' (s, b) (s', b')).trans ?_
  have cells : ∀ {e e' : Cell m} {U V : List (Rung m)} {hU : wordAct Rung.act U x = z}
      {hV : wordAct Rung.act V x = z} {t t' : ℤ} (he : e ∈ cellsDeg x U V (t - t'))
      (he' : e' ∈ cellsDeg x U V (t - t')), e = e' →
      (webHom he : FoamZero.web U t hU ⟶ FoamZero.web V t' hV) = webHom he' := fun _ _ h => by
    subst h
    rfl
  by_cases h₁ : b = b'
  · subst h₁
    rw [B'.mat_eq_zero (by simp), Splitting.tensorHom_zero_right, smul_zero, add_zero,
      B'.delta_self, mA]
    refine (tensorHom_webHom_id (hu' := hwB b) (s := -B.deg b) (hmA s s')).trans ?_
    refine congrArg (fun f => (webCompIso (hwA s) (-A.deg s) (hwB b) (-B.deg b)).hom ≫ f ≫
      (webCompIso (hwA s') (-A.deg s') (hwB b) (-B.deg b)).inv) ?_
    exact cells _ _ (if_pos rfl).symm
  · rw [B'.delta_of_ne h₁, Splitting.tensorHom_zero_right, zero_add]
    by_cases h₂ : s = s'
    · subst h₂
      rw [A'.delta_self, mB]
      refine (congrArg _ (tensorHom_id_webHom (hmB b b'))).trans ?_
      refine ((Preadditive.comp_zsmul _ _ _).symm.trans
        (congrArg _ (Preadditive.zsmul_comp _ _ _).symm)).trans ?_
      refine congrArg (fun f => (webCompIso (hwA s) (-A.deg s) (hwB b) (-B.deg b)).hom ≫ f ≫
        (webCompIso (hwA s) (-A.deg s) (hwB b') (-B.deg b')).inv) ?_
      exact (webHom_zsmul _ _).trans (cells _ _ ((if_neg h₁).trans (if_pos rfl)).symm)
    · rw [A'.delta_of_ne h₂, Splitting.tensorHom_zero_left, smul_zero,
        cells (hd (s, b) (s', b')) (zero_mem _) ((if_neg h₁).trans (if_neg h₂)), webHom_zero,
        zero_comp, comp_zero]
      rfl

end FoamCat.Sl2
