/-
Capping outgoing circles does not change the entries of a surface.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.CapsUnion
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Colours

/-!
# Capping circles keeps the entries

Strips and the annuli that cap circles can carry the colours that a surface has on its free
boundary, and colour the new intervals alike.  So gluing them to a surface does not change which
incoming intervals are alone on their boundary circles.

## Main definitions

* `FurtherNotions.CircleCap.KeepsColours`: chains of surfaces that can carry all colours.

## Main results

* `FurtherNotions.CircleCap.IsCaps.keepsColours`: strips and caps are such chains.
* `FurtherNotions.CircleCap.entriesProj_glueChain`: the projection to the surfaces with given entries
  commutes with gluing such chains.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ}
  {α α' β β' γ : OpenClosedBoundary L} {D : Type}

/-- For all colours on the incoming intervals, the chain is one of coloured surfaces, with colours
before the outgoing intervals that are among those after the incoming ones, or a given colour. -/
def KeepsColours (x : SurfaceChains K d α β) : Prop :=
  ∀ (D : Type) (c : D) (s t : Fin α.numOpen → D), ∃ s' t' : Fin β.numOpen → D,
    (∀ o, t' o ∈ insert c (Set.range t)) ∧
      ∃ y : SurfaceChains K d (colourEnds α s t) (colourEnds β s' t'), mapChains Prod.fst K d y = x

theorem KeepsColours.glue {x : SurfaceChains K d α β} {y : SurfaceChains K d β γ}
    (hx : KeepsColours x) (hy : KeepsColours y) : KeepsColours (glueChain K d α β γ x y) := by
  intro D c s t
  obtain ⟨s₁, t₁, h₁, x, rfl⟩ := hx D c s t
  obtain ⟨s₂, t₂, h₂, y, rfl⟩ := hy D c s₁ t₁
  refine ⟨s₂, t₂, fun o => ?_, glueChain K d _ _ _ x y, mapChains_glueChain Prod.fst x y⟩
  obtain h | ⟨i, h⟩ := h₂ o
  · exact .inl h
  · exact h ▸ h₁ i

omit [CharZero K] in
theorem KeepsColours.smul {x : SurfaceChains K d α β} (hx : KeepsColours x) (k : K) :
    KeepsColours (k • x) := by
  intro D c s t
  obtain ⟨s', t', h, x, rfl⟩ := hx D c s t
  exact ⟨s', t', h, k • x, map_smul _ _ _⟩

theorem keepsColours_surfaceRelabel (e : BoundaryIso α β) :
    KeepsColours (surfaceRelabel K d e) := by
  intro D c s t
  let f : BoundaryIso (colourEnds α s t)
      (colourEnds β (s ∘ e.intervals.symm) (t ∘ e.intervals.symm)) :=
    ⟨e.closed, e.intervals, fun o => Prod.ext (e.src_eq o) (by simp),
      fun o => Prod.ext (e.tgt_eq o) (by simp)⟩
  exact ⟨_, _, fun o => .inr ⟨_, rfl⟩, surfaceRelabel K d f, mapChains_surfaceRelabel Prod.fst f⟩

/-- Moving identifications past a chain. -/
theorem comp_comp_eq {e : BoundaryIso α β} {f : BoundaryIso α' β'} {g : BoundaryIso β' α'}
    {x : SurfaceChains K d α α'} {y : SurfaceChains K d β β'}
    (h : glueChain K d _ _ _ x (surfaceRelabel K d f) =
      glueChain K d _ _ _ (surfaceRelabel K d e) y)
    (hf : f.trans g = .refl α') :
    glueChain K d _ _ _ (surfaceRelabel K d e) (glueChain K d _ _ _ y (surfaceRelabel K d g)) =
      x := by
  rw [← glueChain_assoc, ← h, glueChain_assoc, glueChain_surfaceRelabel, hf, surfaceRelabel_refl,
    glueChain_id]

theorem append_mk {A B : Type*} {m n : ℕ} (f : Fin m → A) (g : Fin n → A) (s : Fin m → B)
    (t : Fin n → B) (o : Fin (m + n)) : (Fin.append f g o, Fin.append s t o) =
      Fin.append (fun o => (f o, s o)) (fun o => (g o, t o)) o := by
  induction o using Fin.addCases <;> simp

/-- The colours of a union are those of its parts. -/
def unionColours (s t : Fin α.numOpen → D) (s' t' : Fin β.numOpen → D) :
    BoundaryIso ((colourEnds α s t).union (colourEnds β s' t'))
      (colourEnds (α.union β) (Fin.append s s') (Fin.append t t')) :=
  ⟨.refl _, .refl _, append_mk _ _ _ _, append_mk _ _ _ _⟩

theorem KeepsColours.union {x : SurfaceChains K d α α'} {y : SurfaceChains K d β β'}
    (hx : KeepsColours x) (hy : KeepsColours y) :
    KeepsColours (unionChains K d α α' β β' x y) := by
  intro D c s t
  obtain ⟨s₁, s₂, rfl⟩ : ∃ s₁ s₂, s = Fin.append s₁ s₂ := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨t₁, t₂, rfl⟩ : ∃ t₁ t₂, t = Fin.append t₁ t₂ := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨s₁', t₁', h₁, x, rfl⟩ := hx D c s₁ t₁
  obtain ⟨s₂', t₂', h₂, y, rfl⟩ := hy D c s₂ t₂
  refine ⟨_, _, Fin.addCases (fun o => ?_) fun o => ?_,
    glueChain K d _ _ _ (surfaceRelabel K d (unionColours s₁ t₁ s₂ t₂).symm)
      (glueChain K d _ _ _ (unionChains K d _ _ _ _ x y)
        (surfaceRelabel K d (unionColours s₁' t₁' s₂' t₂'))), ?_⟩
  · rw [Fin.append_left]
    exact (h₁ o).imp id fun ⟨i, hi⟩ => ⟨Fin.castAdd _ i, (Fin.append_left ..).trans hi⟩
  · rw [Fin.append_right]
    exact (h₂ o).imp id fun ⟨i, hi⟩ => ⟨Fin.natAdd _ i, (Fin.append_right ..).trans hi⟩
  · let e := BoundaryIso.unionMapBranes Prod.fst (colourEnds α s₁ t₁) (colourEnds β s₂ t₂)
    have he : (unionColours s₁ t₁ s₂ t₂).symm.mapBranes Prod.fst = e :=
      BoundaryIso.ext_apply (fun _ => rfl) fun _ => rfl
    rw [mapChains_glueChain, mapChains_glueChain, mapChains_surfaceRelabel,
      mapChains_surfaceRelabel, he]
    exact comp_comp_eq (mapChains_unionChains Prod.fst x y)
      (BoundaryIso.ext_apply (fun _ => rfl) fun _ => rfl)

/-- The annulus that caps a circle keeps colours. -/
theorem keepsColours_capCell (b : L) : KeepsColours (chainClass K d (capCell b)) := by
  intro D c s t
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -, h'⟩ := isNodal_capCell (b, c)
  let l : CellList (colourEnds (circleBoundary L) s t)
    (colourEnds (capInterval b) (fun _ => c) fun _ => c) := capCell (b, c)
  have hl : l.IsNodal := ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, fun o => o.elim0, h'⟩
  exact ⟨_, _, fun _ => .inl rfl, chainClass K d l, mapChains_chainClass Prod.fst hl⟩

theorem keepsColours_caps (b : L) (n : ℕ) : KeepsColours (caps K d b n) := by
  induction n with
  | zero => exact keepsColours_surfaceRelabel (.refl _)
  | succ n ih => exact ih.union (keepsColours_capCell b)

/-- **Strips and caps keep colours.** -/
theorem IsCaps.keepsColours {b : L} {J : Set (Fin β.numOpen)} {n : ℕ} {x : SurfaceChains K d α β}
    (h : IsCaps b J n x) : KeepsColours x := by
  obtain ⟨X, -, e, f, k, -, -, h⟩ := h
  rw [← comp_surfaceRelabel_symm f x, h]
  exact (((keepsColours_surfaceRelabel e).glue ((keepsColours_surfaceRelabel (.refl X)).union
    (keepsColours_caps b n))).smul k).glue (keepsColours_surfaceRelabel f.symm)

/-- **Gluing surfaces that can carry all colours**, such as annuli that cap circles, to the outgoing
boundaries keeps the entries. -/
theorem entriesProj_glueChain {z : SurfaceChains K d β γ} (hα : α.numClosed = 0)
    (h : KeepsColours z) (I : Set (Fin α.numOpen)) (x : SurfaceChains K d α β) :
    entriesProj I (glueChain K d α β γ x z) = glueChain K d α β γ (entriesProj I x) z := by
  refine LinearMap.congr_fun (f := entriesProj I ∘ₗ (glueChain K d α β γ).flip z)
    (g := (glueChain K d α β γ).flip z ∘ₗ entriesProj I) (surfaceChains_ext fun l hl => ?_) x
  obtain ⟨D, s, t, s', t', l, hl', rfl, hinj, hne⟩ := exists_colouring hl
  obtain ⟨s'', t'', h'', z, rfl⟩ := h _ none s' t'
  have hI := isInvariant_hasEntries (β := β) I
  have hI' := isInvariant_hasEntries (β := γ) I
  -- the colours on the boundary tell which surfaces have these entries
  have key {δ : OpenClosedBoundary (L × Option D)} (m : CellList (colourEnds α s t) δ)
      (hm : m.IsNodal) (h : ∀ o ∈ I, ∀ o', δ.tgt o' ≠ (α.src o, s o)) :
      HasEntries (m.mapBranes Prod.fst) I ↔ ∀ o ∈ I, (α.tgt o, t o) = (α.src o, s o) := by
    refine hasEntries_mapBranes_iff.trans (hasEntries_iff hm hα fun o ho e he => ?_)
    obtain o' | o' := e
    · exact congrArg _ (Sum.inl_injective
        (hinj (a₁ := .inl o') (a₂ := .inl o) (congrArg Prod.snd he)))
    · exact absurd he (h o ho o')
  have h₁ := key l hl' fun o _ o' e => by
    cases hinj (a₁ := .inr o') (a₂ := .inl o) (congrArg Prod.snd e)
  have h₂ (m : CellList (colourEnds α s t) (colourEnds γ s'' t'')) (hm : m.IsNodal) :=
    key m hm fun o _ o' e => by
      obtain h | ⟨i, h⟩ := h'' o'
      · exact hne (.inl o) ((congrArg Prod.snd e).symm.trans h)
      · cases hinj (a₁ := .inr i) (a₂ := .inl o) (h.trans (congrArg Prod.snd e))
  have e : glueChain K d α β γ (chainClass K d (l.mapBranes Prod.fst)) (mapChains Prod.fst K d z) =
      mapChains Prod.fst K d (glueChain K d _ _ _ (chainClass K d l) z) := by
    rw [mapChains_glueChain, mapChains_chainClass _ hl']
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply, e]
  by_cases hP : HasEntries (l.mapBranes Prod.fst) I
  · rw [entriesProj, entriesProj, hI.proj_chainClass hl hP, e]
    refine LinearMap.congr_fun (f := hI'.proj K d ∘ₗ mapChains Prod.fst K d)
      (g := mapChains (α := colourEnds α s t) (β := colourEnds γ s'' t'') Prod.fst K d)
      (surfaceChains_ext fun m hm => ?_) _
    rw [LinearMap.comp_apply, mapChains_chainClass _ hm]
    exact hI'.proj_chainClass (hm.mapBranes _) ((h₂ m hm).2 (h₁.1 hP))
  · rw [entriesProj, entriesProj, hI.proj_chainClass_of_not hl hP, map_zero, LinearMap.zero_apply]
    refine LinearMap.congr_fun (f := hI'.proj K d ∘ₗ
      mapChains (α := colourEnds α s t) (β := colourEnds γ s'' t'') Prod.fst K d)
      (g := 0) (surfaceChains_ext fun m hm => ?_) _
    rw [LinearMap.comp_apply, mapChains_chainClass _ hm]
    exact hI'.proj_chainClass_of_not (hm.mapBranes _) fun h => hP (h₁.2 ((h₂ m hm).1 h))

end FurtherNotions.CircleCap

end
