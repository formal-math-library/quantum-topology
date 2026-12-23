/-
The top eigenspace of an element with solvable centraliser in a simple Lie algebra.
-/
import Mathlib.Algebra.Lie.LieTheorem
import Canon.Lemmas.Lie.FixedPointFreePair.FiniteOrder

/-!
# The top eigenspace

Let `x` be an element of a simple complex Lie algebra whose adjoint action is diagonalisable with
integral eigenvalues at most `M` and whose centraliser is solvable.  By Lie's theorem the
centraliser has an eigenvector of eigenvalue `M` for `x`; the words in the negative eigenvectors on
it span an ideal, hence the eigenspace for `M` is a line.

## Main results

* `LieAlgebra.exists_eq_smul_of_top_eigenspace`: the top eigenspace is a line.
-/

open Module Module.End

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- Brackets add eigenvalues of an adjoint action. -/
theorem lie_mem_eigenspace_ad {x u v : g} {a b : ℂ} (hu : u ∈ eigenspace (ad ℂ g x) a)
    (hv : v ∈ eigenspace (ad ℂ g x) b) : ⁅u, v⁆ ∈ eigenspace (ad ℂ g x) (a + b) := by
  rw [mem_eigenspace_iff, ad_apply] at hu hv ⊢
  rw [leibniz_lie, hu, hv, smul_lie, lie_smul, add_smul]

variable [FiniteDimensional ℂ g] [IsSimple ℂ g]

/-- In a simple algebra the top eigenspace of an element with solvable centraliser and integral
spectrum bounded above is a line. -/
theorem exists_eq_smul_of_top_eigenspace (x : g) {M : ℤ}
    (htop : ⨆ (n : ℤ) (_ : n ≤ M), eigenspace (ad ℂ g x) (n : ℂ) = ⊤)
    (hsolv : ∀ K : LieSubalgebra ℂ g, K.toSubmodule = eigenspace (ad ℂ g x) 0 → IsSolvable K)
    {v w : g} (hv : v ∈ eigenspace (ad ℂ g x) (M : ℂ)) (hv0 : v ≠ 0)
    (hw : w ∈ eigenspace (ad ℂ g x) (M : ℂ)) : ∃ c : ℂ, w = c • v := by
  set E : ℤ → Submodule ℂ g := fun n => eigenspace (ad ℂ g x) (n : ℂ) with hE
  have hind : iSupIndep E := (eigenspaces_iSupIndep (ad ℂ g x)).comp Int.cast_injective
  have hlie : ∀ {a b : ℤ} {p q : g}, p ∈ E a → q ∈ E b → ⁅p, q⁆ ∈ E (a + b) :=
    fun {a b p q} hp hq => by
      simpa [hE] using lie_mem_eigenspace_ad hp hq
  have hhigh : ∀ n, M < n → E n = ⊥ := fun n hn => by
    rw [← Submodule.eq_of_le_of_iSupIndep (E := fun k => ⨆ (_ : k ≤ M), E k)
      (fun k => iSup_le fun _ => le_rfl) htop hind n, iSup_neg (not_le.2 hn)]
  let K : LieSubalgebra ℂ g :=
    { E 0 with lie_mem' := fun {p q} hp hq => by simpa using hlie hp hq }
  have : IsSolvable K := hsolv K (by simp [K, hE])
  let T : LieSubmodule ℂ K g :=
    { E M with lie_mem := fun {p q} hq => by simpa using hlie p.2 hq }
  have : Nontrivial T := nontrivial_of_ne ⟨v, hv⟩ 0 fun e => hv0 (congrArg Subtype.val e)
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ K T
  obtain ⟨⟨u₀, hu₀⟩, hne⟩ := exists_ne (0 : LieModule.weightSpace T χ)
  rw [LieModule.mem_weightSpace] at hu₀
  set v₀ : g := (u₀ : g) with hv₀
  have hv₀M : v₀ ∈ E M := u₀.2
  have hv₀0 : v₀ ≠ 0 := fun e => hne (Subtype.ext (Subtype.ext e))
  -- the subspace spanned by the words in negative eigenvectors
  set W : Submodule ℂ g := sInf {Y | v₀ ∈ Y ∧ ∀ n, n < 0 → ∀ p ∈ E n, ∀ y ∈ Y, ⁅p, y⁆ ∈ Y}
    with hW
  have hvW : v₀ ∈ W := Submodule.mem_sInf.2 fun Y hY => hY.1
  have hWstable : ∀ n, n < 0 → ∀ p ∈ E n, ∀ y ∈ W, ⁅p, y⁆ ∈ W := fun n hn p hp y hy =>
    Submodule.mem_sInf.2 fun Y hY => hY.2 n hn p hp y (Submodule.mem_sInf.1 hy Y hY)
  let Z : Submodule ℂ g :=
    { carrier := {y | y ∈ W ∧ ∀ a : g, ⁅a, y⁆ ∈ W}
      add_mem' := fun hy hy' => ⟨add_mem hy.1 hy'.1, fun a => by
        rw [lie_add]; exact add_mem (hy.2 a) (hy'.2 a)⟩
      zero_mem' := ⟨zero_mem _, fun a => by simp⟩
      smul_mem' := fun c y hy => ⟨W.smul_mem c hy.1, fun a => by
        rw [lie_smul]; exact W.smul_mem c (hy.2 a)⟩ }
  have hvZ : v₀ ∈ Z := ⟨hvW, fun a => by
    have ha : a ∈ ⨆ (n : ℤ) (_ : n ≤ M), E n := htop ▸ Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | mem n p hp =>
      by_cases hn : n ≤ M
      · rw [iSup_pos hn] at hp
        rcases lt_trichotomy n 0 with h | h | h
        · exact hWstable n h p hp v₀ hvW
        · subst h
          have := congrArg Subtype.val (hu₀ ⟨p, hp⟩)
          rw [show ⁅p, v₀⁆ = χ ⟨p, hp⟩ • v₀ from this]
          exact W.smul_mem _ hvW
        · have := hlie hp hv₀M
          rw [hhigh _ (by omega), Submodule.mem_bot] at this
          rw [this]; exact zero_mem _
      · rw [iSup_neg hn, Submodule.mem_bot] at hp
        simp [hp]
    | zero => simp
    | add p q _ _ h1 h2 => rw [add_lie]; exact add_mem h1 h2⟩
  have hWZ : W ≤ Z := sInf_le ⟨hvZ, fun n hn p hp y hy =>
    ⟨hWstable n hn p hp y hy.1, fun a => by
      rw [leibniz_lie]
      exact add_mem (hy.2 _) (hWstable n hn p hp _ (hy.2 a))⟩⟩
  let I : LieIdeal ℂ g := { W with lie_mem := fun {a y} hy => (hWZ hy).2 a }
  have hI : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun e => hv₀0 (by
    have : v₀ ∈ I := hvW
    simpa [e] using this)
  -- the subspace lies below `M`, apart from the line of the eigenvector
  have hbelow : W ≤ Submodule.span ℂ {v₀} ⊔ ⨆ (n : ℤ) (_ : n < M), E n := by
    refine sInf_le ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self _),
      fun n hn p hp y hy => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [lie_add, lie_smul]
    refine Submodule.mem_sup_right (add_mem (Submodule.smul_mem _ c
      (Submodule.mem_iSup_of_mem (n + M) (Submodule.mem_iSup_of_mem (by omega)
        (hlie hp hv₀M)))) ?_)
    clear hy
    induction hb using Submodule.iSup_induction' with
    | mem k q hq =>
      by_cases hk : k < M
      · rw [iSup_pos hk] at hq
        exact Submodule.mem_iSup_of_mem (n + k) (Submodule.mem_iSup_of_mem (by omega) (hlie hp hq))
      · rw [iSup_neg hk, Submodule.mem_bot] at hq
        simp [hq]
    | zero => simp
    | add q q' _ _ h1 h2 => rw [lie_add]; exact add_mem h1 h2
  have hline : ∀ u ∈ E M, ∃ c : ℂ, u = c • v₀ := fun u hu => by
    have hmem : u ∈ Submodule.span ℂ {v₀} ⊔ ⨆ (n : ℤ) (_ : n ≠ M), E n :=
      SetLike.le_def.1 (sup_le_sup_left (biSup_mono fun n (hn : n < M) => hn.ne) _)
        (hbelow (show u ∈ I from hI ▸ LieSubmodule.mem_top u))
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    refine ⟨c, ?_⟩
    have hb0 : b = 0 := Submodule.disjoint_def.1 (hind M) b
      (by rw [eq_sub_of_add_eq' hab]; exact sub_mem hu ((E M).smul_mem c hv₀M)) hb
    rw [← hab, hb0, add_zero]
  obtain ⟨a, ha⟩ := hline v hv
  obtain ⟨b, hb⟩ := hline w hw
  have ha0 : a ≠ 0 := fun e => hv0 (by rw [ha, e, zero_smul])
  exact ⟨b / a, by rw [hb, ha, smul_smul, div_mul_cancel₀ _ ha0]⟩

end LieAlgebra
