/-
Exactness modulo two of a slice from that of a slice with which it is cut and glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Caps

/-!
# Exactness and crossings

A closed three-orbifold `A` is cut along a closed surface which does not separate it, and glued
crosswise to a closed three-orbifold `B` with one generator.  The result is `Y`.  The bordisms
between them are cut in another way along a slice `K` with two generators.  An automorphism of the
bundle exchanges these two, and it moves the generators of `A`.  If the cycles of `Y` are boundaries
then so are those of `A`.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.IsExact.of_crossing`
-/

open scoped Quaternion
open Finsupp Function Matrix

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism ModTwoSlice

/-- **Exactness modulo two** passes from a crossing to the slice with which it began. -/
theorem ModTwoSlice.IsExact.of_crossing {A B K Y : ModTwoSlice} (hY : Y.IsExact)
    {W : Bordism (Sum.elim (Sum.elim (fun _ : Unit => A) fun _ : Unit => B) noSlice)
      (Sum.elim noSlice fun _ : Unit => Y)}
    {W' : Bordism (Sum.elim noSlice fun _ : Unit => Y)
      (Sum.elim (Sum.elim (fun _ : Unit => A) fun _ : Unit => B) noSlice)}
    {V₁ : Bordism (Sum.elim (Sum.elim (fun _ : Unit => A) fun _ : Unit => B) noSlice)
      (Sum.elim noSlice (Sum.elim (fun _ : Unit => A) fun _ : Unit => B))}
    {L L₁ : Bordism (Sum.elim (fun _ : Unit => A) noSlice)
      (Sum.elim (fun _ : Unit => A) fun _ : Unit => K)}
    {R R₁ : Bordism (Sum.elim (fun _ : Unit => B) fun _ : Unit => K)
      (Sum.elim (fun _ : Unit => B) noSlice)}
    {V₂ : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => B)
      (Sum.elim (fun _ : Unit => A) fun _ : Unit => B)}
    {C : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim noSlice noSlice)}
    {C' : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => K)}
    {Z : Bordism (Sum.elim (fun _ : Unit => A) noSlice) (Sum.elim (fun _ : Unit => A) noSlice)}
    {Z' : Bordism (Sum.elim noSlice fun _ : Unit => B) (Sum.elim noSlice fun _ : Unit => B)}
    {X : Bordism (fun _ : Unit => A) fun _ : Unit => A}
    {X' : Bordism (fun _ : Unit => B) fun _ : Unit => B}
    {l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ c₁ c₂ c₃ c₄ c₁' c₂' c₃' c₄' j₁ j₂ j₃ j₄ j₅ i₁ i₂ i₃ i₄ i₅}
    (h₁ : V₁.IsComposite W W' l₁ r₁ c₁ c₁') (h₂ : V₂.IsComposite L R l₂ r₂ c₂ c₂')
    (hV : (V₁.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism V₂ j₁ i₁)
    -- the tubes are closed
    (h₃ : Z.IsComposite L₁ C l₃ r₃ c₃ c₃') (hL : L₁.IsIsomorphism L j₂ i₂)
    (hZ : (Z.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsIsomorphism X j₃ i₃)
    (hX : X.IsCylinder) (h₄ : Z'.IsComposite C' R₁ l₄ r₄ c₄ c₄') (hR : R₁.IsIsomorphism R j₄ i₄)
    (hZ' : (Z'.reindex (Equiv.emptySum _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism X' j₅ i₅)
    (hX' : X'.IsCylinder)
    -- the automorphism
    {U₁ : V₁.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U₂ : V₂.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {a a' : A.datum.Symmetries Unit} {b b' : B.datum.Symmetries Unit}
    {k : K.datum.Symmetries Unit} {y : Y.datum.Symmetries Unit}
    (hU : ∀ x q, i₁ x (U₁ x q) = U₂ (j₁ x) (i₁ x q))
    (hW : W.IsSymmetry (fun _ x => U₁ (l₁ x))
      (Sum.rec (Sum.rec (Sum.rec (fun _ => a) fun _ => b) isEmptyElim)
        (Sum.rec isEmptyElim fun _ => y)))
    (hW' : W'.IsSymmetry (fun _ x => U₁ (r₁ x))
      (Sum.rec (Sum.rec isEmptyElim fun _ => y)
        (Sum.rec (Sum.rec (fun _ => a') fun _ => b') isEmptyElim)))
    (hLa : L.IsSymmetry (fun _ x => U₂ (l₂ x))
      (Sum.rec (Sum.rec (fun _ => a) isEmptyElim) (Sum.rec (fun _ => a') fun _ => k)))
    (hRa : R.IsSymmetry (fun _ x => U₂ (r₂ x))
      (Sum.rec (Sum.rec (fun _ => b) fun _ => k) (Sum.rec (fun _ => b') isEmptyElim)))
    (hVa : V₂.IsSymmetry (fun _ => U₂) (Sum.rec (Sum.rec (fun _ => a) fun _ => b)
      (Sum.rec (fun _ => a') fun _ => b')))
    (hVa' : (V₁.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).IsSymmetry
      (fun _ => U₁) (Sum.rec (Sum.rec (fun _ => a) fun _ => b)
        (Sum.rec (fun _ => a') fun _ => b')))
    (hd : a.Detects ∧ a'.Detects ∧ b.Detects ∧ b'.Detects ∧ k.Detects ∧ y.Detects)
    (hy : y.perm () = 1) (ha' : a'.perm () = 1)
    -- the generators
    (ha : Involutive (a.perm ())) (ha0 : ∀ s, a.perm () s ≠ s)
    (had : ∀ s t, A.differential (a.perm () s) (a.perm () t) = A.differential s t)
    (hdd : ∀ s, ∃ c : ZMod 2, A.boundary (A.boundary (single s 1)) = single s c)
    (hB : ∀ s t : B.Generator, s = t) [Nonempty B.Generator]
    (hK : ∀ s t : K.Generator, t = s ∨ t = k.perm () s) [Nonempty K.Generator]
    (hK0 : ∀ s, k.perm () s ≠ s) : A.IsExact := by
  obtain ⟨hda, hda', hdb, hdb', hdk, hdy⟩ := hd
  obtain ⟨m⟩ := ‹Nonempty B.Generator›
  obtain ⟨n⟩ := ‹Nonempty K.Generator›
  have hB' : Subsingleton B.Generator := ⟨hB⟩
  -- the numbers on the parts
  obtain ⟨f, hf, hf0⟩ := hW.exists_isKeptCount
    (Sum.rec (Sum.rec (Sum.rec (fun _ => hda) fun _ => hdb) isEmptyElim)
      (Sum.rec isEmptyElim fun _ => hdy))
  obtain ⟨g, hg, hg0⟩ := hW'.exists_isKeptCount
    (Sum.rec (Sum.rec isEmptyElim fun _ => hdy)
      (Sum.rec (Sum.rec (fun _ => hda') fun _ => hdb') isEmptyElim))
  obtain ⟨l, hl, -⟩ := hLa.exists_isKeptCount
    (Sum.rec (Sum.rec (fun _ => hda) isEmptyElim) (Sum.rec (fun _ => hda') fun _ => hdk))
  obtain ⟨r, hr, -⟩ := hRa.exists_isKeptCount
    (Sum.rec (Sum.rec (fun _ => hdb) fun _ => hdk) (Sum.rec (fun _ => hdb') isEmptyElim))
  obtain ⟨c, hc⟩ := exists_isHomotopic_outgoing h₃ hL hZ hX hl
  obtain ⟨c', b₀, -, hc'⟩ := exists_isHomotopic_incoming h₄ hR hZ' hX' hr
  -- the two generators of `K`
  have hsum {M : Type} [AddCommMonoid M] (φ : K.Generator → M) :
      ∑ x, φ x = φ n + φ (k.perm () n) :=
    Fintype.sum_eq_add _ _ (hK0 n).symm fun x hx => ((hK n x).elim hx.1 hx.2).elim
  let l₀ : Matrix A.Generator A.Generator (ZMod 2) := of fun s t =>
    l (Sum.rec (Sum.rec (fun _ => s) isEmptyElim) (Sum.rec (fun _ => t) fun _ => n))
  have hl' (s t) : l (Sum.rec (Sum.rec (fun _ => s) isEmptyElim)
      (Sum.rec (fun _ => t) fun _ => k.perm () n)) = l₀ (a.perm () s) t := by
    refine Eq.trans (congrArg l (funext ?_)) (hl.apply_perm hLa () _)
    exact Sum.rec (Sum.rec (fun _ => (ha s).symm) isEmptyElim)
      (Sum.rec (fun _ => (congrArg (· t) ha').symm) fun _ => rfl)
  have hr' : r (Sum.rec (Sum.rec (fun _ => m) fun _ => k.perm () n)
      (Sum.rec (fun _ => m) isEmptyElim)) = r (Sum.rec (Sum.rec (fun _ => m) fun _ => n)
        (Sum.rec (fun _ => m) isEmptyElim)) := by
    refine Eq.trans (congrArg r (funext ?_)) (hr.apply_perm hRa () _)
    exact Sum.rec (Sum.rec (fun _ => hB _ _) fun _ => rfl) (Sum.rec (fun _ => hB _ _) isEmptyElim)
  have hr1 : r (Sum.rec (Sum.rec (fun _ => m) fun _ => n) (Sum.rec (fun _ => m) isEmptyElim)) =
      1 := by
    have h1 := congrFun₂ hc' m m
    rw [show B.differential = 0 from Matrix.ext fun s t => hB s t ▸ B.differential_self s,
      Matrix.zero_mul, Matrix.mul_zero, hsum, add_zero] at h1
    have h2 : ∀ x y ρ : ZMod 2, x * ρ + y * ρ + 1 = 0 → ρ = 1 := by decide
    refine h2 (c' n) (c' (k.perm () n)) _ (Eq.trans ?_ h1)
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg (c' _ * ·) hr'.symm))
      (Matrix.one_apply_eq m).symm
  -- the numbers on the composites
  obtain ⟨v, hv, -⟩ := hVa'.exists_isKeptCount
    (Sum.rec (Sum.rec (fun _ => hda) fun _ => hdb) (Sum.rec (fun _ => hda') fun _ => hdb'))
  obtain ⟨b₁, hb₁, h1⟩ := hV.exists_boundary_eq hVa' hVa (fun _ => hU)
    (Sum.rec (Sum.rec (fun _ => hda) fun _ => hdb) (Sum.rec (fun _ => hda') fun _ => hdb')) hv
    (h₂.isKeptCount (fun _ => hVa.exists_isBundleMap ()) hl hr)
  have hV₁ : V₁.IsSymmetry (fun _ : Unit => U₁)
      (Sum.rec (Sum.rec (Sum.rec (fun _ => a) fun _ => b) isEmptyElim)
        (Sum.rec isEmptyElim (Sum.rec (fun _ => a') fun _ => b'))) :=
    ⟨hVa'.1, Sum.rec hVa'.2 isEmptyElim, Sum.rec isEmptyElim hVa'.3⟩
  obtain ⟨b₂, hb₂, h2⟩ := hV₁.exists_boundary_eq
    (Sum.rec (Sum.rec (Sum.rec (fun _ => hda) fun _ => hdb) isEmptyElim)
      (Sum.rec isEmptyElim (Sum.rec (fun _ => hda') fun _ => hdb')))
    (h₁.isKeptCount (fun _ => hVa'.exists_isBundleMap ()) hf hg) hv.of_reindex
  replace h1 := EndFunction.isHomotopic (A := A) (τ := a.perm ()) (i := .inl (.inl ()))
    (k := .inr (.inl ())) rfl rfl rfl rfl (Sum.rec
      (Sum.rec (fun _ => .inl rfl) fun _ => .inr (.inr hB'))
      (Sum.rec (fun _ => .inr (.inl rfl)) fun _ => .inr (.inr hB')))
    (p := fun s t => Sum.rec (Sum.rec (fun _ => s) fun _ => m) (Sum.rec (fun _ => t) fun _ => m))
    (fun _ _ => .rfl) (fun _ _ => .rfl) h1 fun s t => (congrArg b₁ (funext (Sum.rec
      (Sum.rec (fun _ => rfl) fun _ => hB _ _)
      (Sum.rec (fun _ => (congrArg (· t) ha').symm) fun _ => hB _ _)))).trans (hb₁ () _)
  replace h2 := EndFunction.isHomotopic (A := A) (τ := a.perm ()) (i := .inl (.inl (.inl ())))
    (k := .inr (.inr (.inl ()))) rfl rfl rfl rfl (Sum.rec
      (Sum.rec (Sum.rec (fun _ => .inl rfl) fun _ => .inr (.inr hB')) isEmptyElim)
      (Sum.rec isEmptyElim (Sum.rec (fun _ => .inr (.inl rfl)) fun _ => .inr (.inr hB'))))
    (p := fun s t => Sum.rec (Sum.rec (Sum.rec (fun _ => s) fun _ => m) isEmptyElim)
      (Sum.rec isEmptyElim (Sum.rec (fun _ => t) fun _ => m)))
    (fun _ _ => .rfl) (fun _ _ => .rfl) h2 fun s t => (congrArg b₂ (funext (Sum.rec
      (Sum.rec (Sum.rec (fun _ => rfl) fun _ => hB _ _) isEmptyElim) (Sum.rec isEmptyElim
        (Sum.rec (fun _ => (congrArg (· t) ha').symm) fun _ => hB _ _))))).trans (hb₂ () _)
  -- chain maps
  have h3 := EndFunction.of_boundary (A := A) (A' := Y) (ε := endSign _ _)
    (i := .inl (.inl (.inl ()))) (k := .inr (.inr ())) rfl rfl rfl rfl (Sum.rec
      (Sum.rec (Sum.rec (fun _ => .inl rfl) fun _ => .inr (.inr hB')) isEmptyElim)
      (Sum.rec isEmptyElim fun _ => .inr (.inl rfl)))
    (p := fun s t => Sum.rec (Sum.rec (Sum.rec (fun _ => s) fun _ => m) isEmptyElim)
      (Sum.rec isEmptyElim fun _ => t)) (fun _ _ => .rfl) (fun _ _ => .rfl) f
  have h4 := EndFunction.of_boundary (A := Y) (A' := A) (ε := endSign _ _) (i := .inl (.inr ()))
    (k := .inr (.inl (.inl ()))) rfl rfl rfl rfl (Sum.rec
      (Sum.rec isEmptyElim fun _ => .inl rfl)
      (Sum.rec (Sum.rec (fun _ => .inr (.inl rfl)) fun _ => .inr (.inr hB')) isEmptyElim))
    (p := fun s t => Sum.rec (Sum.rec isEmptyElim fun _ => s)
      (Sum.rec (Sum.rec (fun _ => t) fun _ => m) isEmptyElim)) (fun _ _ => .rfl) (fun _ _ => .rfl) g
  rw [hf0] at h3
  rw [hg0] at h4
  rw [hsum] at hc
  refine hY.of_isHomotopic (l := l₀) ha ha0 had hdd h3.symm h4.symm (Matrix.ext fun s t => ?_)
    (h2.trans ?_) ((congrArg (IsHomotopic 1 · 1) (congrArg₂ (· + ·) rfl
      (congrArg (c _ • ·) (Matrix.ext hl')))).mp hc)
  · exact (congrArg f (funext (Sum.rec
      (Sum.rec (Sum.rec (fun _ => rfl) fun _ => hB _ _) isEmptyElim)
      (Sum.rec isEmptyElim fun _ => (congrArg (· t) hy).symm)))).trans (hf.apply_perm hW () _)
  · refine (congrArg (IsHomotopic _ _) (Matrix.ext fun s t => (hsum _).trans
      (congrArg₂ (· + ·) ((congrArg (_ * ·) hr1).trans (mul_one _)) ?_))).mp h1
    exact (congrArg₂ (· * ·) (hl' s t) (hr'.trans hr1)).trans (mul_one _)

end FurtherProofs.Orbifold
