/-
Cocycles extended over a set near whose points they are trivial.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.Topology.CechHolonomy

/-!
# Extension of a cocycle from local triviality

Let a cocycle be given on the paths inside a subset `D` of a set `O`.  Assume that every
point of `O` has a neighbourhood in which the cocycle is trivial on the loops of `D`, and
arbitrarily small neighbourhoods which meet `D` in a path-connected set.  Then the cocycle
extends to the paths inside `O`: its potentials near the points of `O` differ by locally constant
factors, also at the points off `D`, and their holonomy is the extension.

## Main result

* `VanKampen.IsCocycleOn.exists_extension_of_local`: the extension.
-/

open Set Topology unitInterval

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- **Extension from local triviality.**  A cocycle on the paths inside a subset `D` of a set
`O` which is trivial, near every point of `O`, on the loops inside `D` extends to a cocycle on
the paths inside `O`, provided that every point of `O` has arbitrarily small neighbourhoods which
meet `D` in a path-connected set. -/
theorem IsCocycleOn.exists_extension_of_local {D O : Set X} (hDO : D ⊆ O)
    {Φ : ∀ a b : X, Path a b → H} (h : IsCocycleOn D Φ)
    (hloc : ∀ x ∈ O, ∃ U ∈ 𝓝 x, ∀ {a : X} (p : Path a a), (∀ t, p t ∈ U ∩ D) → Φ _ _ p = 1)
    (hconn : ∀ x ∈ O, ∀ N ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ N ∧ IsPathConnected (W ∩ D)) :
    ∃ Ψ : ∀ a b : X, Path a b → H, IsCocycleOn O Ψ ∧
      ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ D) → Ψ _ _ p = Φ _ _ p := by
  classical
  choose U₀ hU₀ hkill using fun x : O => hloc x.1 x.2
  let U : O → Set X := fun x => interior (U₀ x)
  have hxU : ∀ x : O, (x : X) ∈ U x := fun x => mem_interior_iff_mem_nhds.2 (hU₀ x)
  -- the potentials
  choose f hf using fun x : O =>
    (h.mono inter_subset_right : IsCocycleOn (U x ∩ D) Φ).exists_potential_of_loops
      fun p hp => hkill x p fun t => ⟨interior_subset (hp t).1, (hp t).2⟩
  -- their quotients are constant on connected parts of the overlaps
  have hconst : ∀ (a b : O) (S : Set X), S ⊆ U a ∩ U b → IsPathConnected (S ∩ D) →
      ∀ d ∈ S ∩ D, ∀ d' ∈ S ∩ D, f b d * (f a d)⁻¹ = f b d' * (f a d')⁻¹ := by
    intro a b S hS hSD d hd d' hd'
    obtain ⟨r, hr⟩ := hSD.joinedIn d hd d' hd'
    have h1 := hf a r fun t => ⟨(hS (hr t).1).1, (hr t).2⟩
    have h2 := hf b r fun t => ⟨(hS (hr t).1).2, (hr t).2⟩
    have e := h1.symm.trans h2
    calc f b d * (f a d)⁻¹ = f b d * ((f a d)⁻¹ * f a d') * (f a d')⁻¹ := by group
      _ = f b d' * (f a d')⁻¹ := by rw [e]; group
  -- auxiliary points off the set
  have hW : ∀ a y : O, ∃ d : X, (y : X) ∈ U a → ∃ W ∈ 𝓝 (y : X),
      W ⊆ U a ∩ U y ∧ IsPathConnected (W ∩ D) ∧ d ∈ W ∩ D := by
    intro a y
    by_cases hya : (y : X) ∈ U a
    · obtain ⟨W, hW, hWs, hWD⟩ := hconn y.1 y.2 (U a ∩ U y)
        ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨hya, hxU y⟩)
      obtain ⟨d, hd⟩ := hWD.nonempty
      exact ⟨d, fun _ => ⟨W, hW, hWs, hWD, hd⟩⟩
    · exact ⟨y, fun h => absurd h hya⟩
  choose d hd using hW
  let g : O → O → H := fun a y =>
    if (y : X) ∈ D then f a y else f a (d a y) * (f y (d a y))⁻¹
  have hquot : ∀ (a b y : O), (y : X) ∈ U a → (y : X) ∈ U b → ∀ S ∈ 𝓝 (y : X), S ⊆ U a ∩ U b →
      IsPathConnected (S ∩ D) → ∀ e ∈ S ∩ D, g b y * (g a y)⁻¹ = f b e * (f a e)⁻¹ := by
    intro a b y hya hyb S hS hSs hSD e he
    by_cases hy : (y : X) ∈ D
    · simp only [g, if_pos hy]
      exact hconst a b S hSs hSD y ⟨mem_of_mem_nhds hS, hy⟩ e he
    · simp only [g, if_neg hy]
      obtain ⟨A, hA, hAs, hAD, hdA⟩ := hd a y hya
      obtain ⟨B, hB, hBs, hBD, hdB⟩ := hd b y hyb
      obtain ⟨W, hW, hWs, hWD⟩ := hconn y.1 y.2 (A ∩ B ∩ S)
        (Filter.inter_mem (Filter.inter_mem hA hB) hS)
      obtain ⟨w, hw, hwD⟩ := hWD.nonempty
      have hA' := hconst y a A (fun x hx => ⟨(hAs hx).2, (hAs hx).1⟩) hAD (d a y) hdA w
        ⟨(hWs hw).1.1, hwD⟩
      have hB' := hconst y b B (fun x hx => ⟨(hBs hx).2, (hBs hx).1⟩) hBD (d b y) hdB w
        ⟨(hWs hw).1.2, hwD⟩
      rw [hA', hB', ← hconst a b S hSs hSD w ⟨(hWs hw).2, hwD⟩ e he]
      group
  let L : Topology.LocalPrimitives O O H :=
    { U := fun a => Subtype.val ⁻¹' U a
      g := g
      isOpen_U := fun a => isOpen_interior.preimage continuous_subtype_val
      exists_mem_U := fun x => ⟨x, hxU x⟩
      eventually_eq := fun a b x hxa hxb => by
        obtain ⟨S, hS, hSs, hSD⟩ := hconn x.1 x.2 (U a ∩ U b)
          ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨hxa, hxb⟩)
        obtain ⟨e, he⟩ := hSD.nonempty
        refine ⟨Subtype.val ⁻¹' interior S,
          (isOpen_interior.preimage continuous_subtype_val).mem_nhds
            (mem_interior_iff_mem_nhds.2 hS), fun y hy hya hyb => ?_⟩
        rw [hquot a b y hya hyb S (mem_interior_iff_mem_nhds.1 hy) hSs hSD e he,
          hquot a b x hxa hxb S hS hSs hSD e he] }
  let Ψ : ∀ a b : X, Path a b → H := fun _ _ r =>
    if hr : ∀ t, r t ∈ O then L.hol (r.subtypeMk hr) else 1
  have hΨ : IsCocycleOn O Ψ := by
    refine ⟨fun r s hr hs => ?_, fun r s hr hs hrs => ?_⟩
    · simp only [Ψ, dif_pos hr, dif_pos hs, dif_pos (Path.trans_mem hr hs),
        Path.subtypeMk_trans r s hr hs (Path.trans_mem hr hs), L.hol_trans]
    · simp only [Ψ, dif_pos hr, dif_pos hs]
      exact L.hol_eq_of_homotopic hrs
  refine ⟨Ψ, hΨ, fun p hp => ?_⟩
  refine IsCocycleOn.eq_of_forall_mem (W := U) (fun _ => isOpen_interior) (hΨ.mono hDO) h
    (fun x hx => mem_iUnion.2 ⟨⟨x, hDO hx⟩, hxU _⟩) (fun x a b r hr hrU => ?_) p hp
  have hrO : ∀ t, r t ∈ O := fun t => hDO (hr t)
  have ha : a ∈ D := by simpa using hr 0
  have hb : b ∈ D := by simpa using hr 1
  simp only [Ψ, dif_pos hrO]
  rw [L.hol_eq_of_forall_mem x (r.subtypeMk hrO) hrU, hf x r fun t => ⟨hrU t, hr t⟩]
  simp only [L, g, if_pos ha, if_pos hb]

end VanKampen
