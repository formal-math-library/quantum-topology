import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamSheaf
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveKernels

/-!
# Divisibility passes to opens cut out by functions commuting with the operators

Let operators `a` on an open `D` of a smooth scheme be such that each is surjective on the common
kernel of those before it in the sections of a quasi-coherent D-module over `D`, and let `W ≤ D` be
covered by basic opens of functions on `D` commuting with the `a`, coming from a ring of such
functions on `W` in which they generate the unit ideal. Then the same holds over `W`.

## Main results

* `LanglandsSatake.surjectiveBelow_of_localizing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.SheafRightQuotient

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {D W : X.left.Opens} (hW : W ≤ D)
  {d : ℕ} {a : Fin d → (differentialOperatorSheaf X).obj.obj (op D)}

/-- Restriction of operators carries multiplication by a function to that by its restriction. -/
theorem resRing_mulOn {U V : X.left.Opens} (h : V ≤ U) (f : Γ(X.left, U)) :
    resRing (differentialOperatorSheaf X) h (mulOn X U f) =
      mulOn X V (restrictSections X h f) :=
  restrictOperators_mulOn h f

variable {U : X.left.Opens}

/-- Sections over a basic open times a power of the function extend. -/
theorem exists_lift_mulOn (hM : ((forgetAction X).obj M).IsLocalizingOn U) (f : Γ(X.left, U))
    (s : M.val.obj (op (X.left.basicOpen f))) :
    ∃ (n : ℕ) (t : M.val.obj (op U)), resHom M (X.left.basicOpen_le f) t =
      (show (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen f)) from
        mulOn X (X.left.basicOpen f) (restrictSections X (X.left.basicOpen_le f) f)) ^ n • s := by
  obtain ⟨n, t, ht⟩ := hM.exists_lift f s
  refine ⟨n, t, ht.trans ?_⟩
  exact congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen f)) => r • s)
    (map_pow (mulOn X (X.left.basicOpen f)) (restrictSections X (X.left.basicOpen_le f) f) n)

/-- A section vanishing on a basic open is killed by a power of the function. -/
theorem exists_torsion_mulOn (hM : ((forgetAction X).obj M).IsLocalizingOn U) (f : Γ(X.left, U))
    (t : M.val.obj (op U)) (ht : resHom M (X.left.basicOpen_le f) t = 0) :
    ∃ n : ℕ, (show (differentialOperatorSheaf X).obj.obj (op U) from mulOn X U f) ^ n • t = 0 := by
  obtain ⟨n, hn⟩ := hM.exists_torsion f t ht
  exact ⟨n, (congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) => r • t)
    (map_pow (mulOn X U) f n).symm).trans hn⟩

/-- **Divisibility over an open covered by basic opens.** -/
theorem surjectiveBelow_of_localizing
    (hMD : ((forgetAction X).obj M).IsLocalizingOn D)
    (hMW : ((forgetAction X).obj M).IsLocalizingOn W)
    {B : Type*} [CommRing B] (φ : B →+* Γ(X.left, W))
    (hφ : ∀ (b : B) (l : Fin d), Commute (mulOn X W (φ b))
      (resElts (differentialOperatorSheaf X) a hW l))
    {ι : Type*} (g : ι → Γ(X.left, D)) (β : ι → B)
    (hgφ : ∀ i, restrictSections X hW (g i) = φ (β i)) (hgW : ∀ i, X.left.basicOpen (g i) ≤ W)
    (hga : ∀ i l, Commute (mulOn X D (g i)) (a l)) (hspan : Ideal.span (Set.range β) = ⊤)
    (h : SurjectiveBelow a (M.val.obj (op D))) :
    SurjectiveBelow (resElts (differentialOperatorSheaf X) a hW) (M.val.obj (op W)) := by
  intro i x hx
  let aW := resElts (differentialOperatorSheaf X) a hW
  let sW : Γ(X.left, W) → (differentialOperatorSheaf X).obj.obj (op W) := fun c => mulOn X W c
  have hφ' : ∀ b l, Commute (sW (φ b)) (aW l) := hφ
  have hmul : ∀ c c', sW (c * c') = sW c * sW c' := fun c c' => map_mul (mulOn X W) c c'
  let I : Ideal B :=
    { carrier := {b | ∃ y : M.val.obj (op W), aW i • y = sW (φ b) • x ∧ KilledBelow aW i y}
      add_mem' := fun {b b'} ⟨y, hy, hk⟩ ⟨y', hy', hk'⟩ =>
        ⟨y + y', by
          rw [smul_add, hy, hy', ← add_smul]
          exact congrArg (· • x) ((map_add (mulOn X W) _ _).symm.trans
            (congrArg sW (map_add φ b b').symm)), fun l hl => by
          rw [smul_add, hk l hl, hk' l hl, add_zero]⟩
      zero_mem' := ⟨0, by
          rw [smul_zero]
          exact ((congrArg (· • x) ((congrArg sW (map_zero φ)).trans (map_zero (mulOn X W)))).trans
            (zero_smul _ x)).symm, fun l _ => smul_zero _⟩
      smul_mem' := fun c b ⟨y, hy, hk⟩ => ⟨sW (φ c) • y, by
          rw [smul_smul, ← (hφ' c i).eq, mul_smul, hy, smul_smul, ← hmul, ← map_mul]
          rfl, fun l hl => by
          rw [smul_smul, ← (hφ' c l).eq, mul_smul, hk l hl, smul_zero]⟩ }
  suffices hpow : ∀ j, ∃ N : ℕ, β j ^ N ∈ I by
    have hI : I = ⊤ := by
      rw [← Ideal.radical_eq_top, eq_top_iff, ← hspan, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hpow j
    obtain ⟨y, hy, hk⟩ := (Ideal.eq_top_iff_one I).1 hI
    refine ⟨y, hy.trans ?_, hk⟩
    exact (congrArg (· • x) ((congrArg sW (map_one φ)).trans (map_one (mulOn X W)))).trans
      (one_smul _ x)
  intro j
  let G : X.left.Opens := X.left.basicOpen (g j)
  have hG : G ≤ D := X.left.basicOpen_le (g j)
  let cD : (differentialOperatorSheaf X).obj.obj (op D) := mulOn X D (g j)
  let cW : (differentialOperatorSheaf X).obj.obj (op W) := sW (φ (β j))
  let cG : (differentialOperatorSheaf X).obj.obj (op G) :=
    mulOn X G (restrictSections X hG (g j))
  have hcD : resRing (differentialOperatorSheaf X) hW cD = cW :=
    (resRing_mulOn hW (g j)).trans (congrArg sW (hgφ j))
  have hcG : resRing (differentialOperatorSheaf X) hG cD = cG := resRing_mulOn hG (g j)
  have hcWG : resRing (differentialOperatorSheaf X) (hgW j) cW = cG := by
    rw [← hcD, resRing_resRing]
    exact hcG
  -- extend `x` from the basic open to `D`, up to a power of the function
  obtain ⟨n, t, ht'⟩ : ∃ (n : ℕ) (t : M.val.obj (op D)),
      resHom M hG t = cG ^ n • resHom M (hgW j) x :=
    exists_lift_mulOn hMD (g j) (resHom M (hgW j) x)
  have htor : ∀ l : Fin d, (l : ℕ) < i → ∃ m : ℕ, cD ^ m • a l • t = 0 := fun l hl => by
    refine exists_torsion_mulOn hMD (g j) (a l • t) ?_
    refine (resHom_smul M hG (a l) t).trans ?_
    rw [ht', smul_smul]
    have hc : Commute ((differentialOperatorSheaf X).obj.map (homOfLE hG).op (a l))
        (cG ^ n) := by
      refine (Commute.pow_left ?_ n).symm
      rw [← hcG]
      exact (hga j l).map (resRing (differentialOperatorSheaf X) hG)
    rw [hc.eq, mul_smul]
    refine (congrArg (cG ^ n • ·) ?_).trans (smul_zero _)
    have e : resRing (differentialOperatorSheaf X) hG (a l) =
        resRing (differentialOperatorSheaf X) (hgW j) (aW l) :=
      (resRing_resRing _ hW (hgW j) (a l)).symm
    refine (congrArg (· • resHom M (hgW j) x) e).trans ?_
    exact ((resHom_smul M (hgW j) (aW l) x).symm.trans (congrArg _ (hx l hl))).trans
      (map_zero _)
  choose m hm using htor
  let N := ∑ l : {l : Fin d // (l : ℕ) < i}, m l.1 l.2
  have hcomm : ∀ (p : ℕ) (l : Fin d), Commute (cD ^ p) (a l) := fun p l =>
    (hga j l).pow_left p
  have hkill : KilledBelow a i (cD ^ N • t) := fun l hl => by
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show m l hl ≤ N from
      Finset.single_le_sum (f := fun l : {l : Fin d // (l : ℕ) < i} => m l.1 l.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨l, hl⟩))
    rw [smul_smul, ← (hcomm N l).eq, mul_smul, hp, add_comm, pow_add, mul_smul, hm l hl,
      smul_zero]
  obtain ⟨y, hy, hky⟩ := h i (cD ^ N • t) hkill
  -- compare on `W`
  let z := aW i • resHom M hW y - cW ^ (N + n) • x
  have hz : resHom M (hgW j) z = 0 := by
    rw [map_sub, sub_eq_zero]
    refine ((congrArg _ (resHom_smul M hW (a i) y).symm).trans (resHom_resHom M _ hW _)).trans ?_
    rw [hy]
    refine (resHom_smul M hG _ t).trans ?_
    rw [ht', smul_smul]
    refine Eq.trans ?_ (resHom_smul M (hgW j) _ x).symm
    refine congrArg (· • resHom M (hgW j) x) ?_
    refine (congrArg (· * cG ^ n)
      ((map_pow (resRing (differentialOperatorSheaf X) hG) cD N).trans
        (congrArg (· ^ N) hcG))).trans ((pow_add cG N n).symm.trans ?_)
    exact ((map_pow (resRing (differentialOperatorSheaf X) (hgW j)) cW _).trans
      (congrArg (· ^ (N + n)) hcWG)).symm
  obtain ⟨p, hp⟩ := exists_torsion_mulOn hMW (restrictSections X hW (g j)) z (by
    have hb : X.left.basicOpen (restrictSections X hW (g j)) ≤ X.left.basicOpen (g j) :=
      (X.left.basicOpen_res (g j) (homOfLE hW).op).trans_le inf_le_right
    exact (resHom_resHom M hb (hgW j) z).symm.trans ((congrArg _ hz).trans (map_zero _)))
  have hp' : cW ^ p • z = 0 :=
    (congrArg (fun c => sW c ^ p • z) (hgφ j).symm).trans hp
  refine ⟨p + (N + n), cW ^ p • resHom M hW y, ?_, fun l hl => ?_⟩
  · rw [smul_sub, sub_eq_zero] at hp'
    rw [smul_smul, ← ((hφ' (β j) i).pow_left p).eq, mul_smul, hp', smul_smul, ← pow_add]
    exact congrArg (· • x) (((congrArg sW (map_pow φ (β j) _)).trans
      (map_pow (mulOn X W) _ _)).symm)
  · rw [smul_smul, ← ((hφ' (β j) l).pow_left p).eq, mul_smul]
    refine (congrArg (cW ^ p • ·) ?_).trans (smul_zero _)
    exact ((resHom_smul M hW (a l) y).symm.trans (congrArg _ (hky l hl))).trans (map_zero _)

end LanglandsSatake

end
