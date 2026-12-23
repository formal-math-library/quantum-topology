/-
The chains on blob diagrams with given cuts and the value at these cuts.
-/
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Contraction
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Subcomplexes

/-!
# The projection to the value at given cuts

## Main definitions

* `FurtherNotions.LocalHocolim.localPart F S`: the complex of chains on blob diagrams without elements
  of `S` in the interiors of blobs.
* `FurtherNotions.LocalHocolim.projection F`: the map to the diagram `F`.
-/

open CategoryTheory FurtherProofs.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.LocalHocolim

variable {C : Type} [LinearOrder C] {K : Type w} [CommRing K]
  (F : (Cuts C)ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ)

/-- The complex of chains on blob diagrams without elements of `S` in the interiors of blobs. -/
def localPart (S : Finset C) : Subcomplex (diff F) where
  part n := localChains F S n
  map_part := diff_mem_localChains
  map_map _ := diff_diff _

/-- The part without blobs, after the removal of all cuts outside `S`. -/
def atEmpty (S : Finset C) : (Finset (Blob C) →₀ Total F) →ₗ[K] Total F :=
  glue (S : Set C)ᶜ ∘ₗ Finsupp.lapply ∅

variable {F} {S S' : Finset C} {n : ℕ} {z : Finset (Blob C) →₀ Total F}

theorem atEmpty_diff (hz : z ∈ localChains F S n) :
    atEmpty F S (diff F z) = inner (atEmpty F S z) := by
  have h : atEmpty F S (mapSets id inner z) = inner (atEmpty F S z) := by
    rw [atEmpty, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lapply_apply,
      Finsupp.lapply_apply, mapSets_id_apply, inner_glue]
  rw [diff_apply, map_add, h, add_eq_left]
  refine (Submodule.mem_bot K).1 (map_mem_of_mem_chainsOn (f := atEmpty F S ∘ₗ setDiff K (Total F))
    (fun E hE x hx => (Submodule.mem_bot K).2 ?_) (sign_mem_localChains hz))
  rw [LinearMap.comp_apply, setDiff_single, map_sum]
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [map_zsmul, atEmpty, LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.single_apply]
  split
  · rw [glue_compl_eq_zero hE ⟨B, hB⟩ hx, smul_zero]
  · rw [map_zero, smul_zero]

theorem atEmpty_mem (hz : z ∈ localChains F S n) :
    atEmpty F S z ∈ supportedOn F fun i => i.1.1 = S ∧ i.2 = n := by
  by_cases h0 : z ∅ = 0
  · rw [atEmpty, LinearMap.comp_apply, Finsupp.lapply_apply, h0, map_zero]
    exact zero_mem _
  · refine glue_mem_supportedOn (fun x q hx hi => ⟨?_, hi.1⟩) (mem_coefficients.1 (hz ∅ h0).2).1
    ext t
    simp only [mem_outside, Set.mem_compl_iff, not_not, Finset.mem_coe]
    exact ⟨fun h => h.2, fun h => ⟨hi.2.1 h, h⟩⟩

theorem inner_apply (w : Total F) (x : Cuts C) (q : ℕ) :
    inner w (x, q) = (F.obj (.toDual x)).d (q + 1) q (w (x, q + 1)) := by
  suffices h : DFinsupp.lapply (x, q) ∘ₗ inner =
      ((F.obj (.toDual x)).d (q + 1) q).hom ∘ₗ (DFinsupp.lapply (x, q + 1) : Total F →ₗ[K] _) from
    congr($h w)
  refine DFinsupp.lhom_ext fun ⟨y, p⟩ a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inner_single, DFinsupp.lapply_apply,
    DFinsupp.lapply_apply]
  by_cases h : (x, q + 1) = (y, p)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine DFinsupp.single_eq_same.trans ?_
    rw [DFinsupp.single_eq_same]
    rfl
  rw [DFinsupp.single_eq_of_ne h, map_zero]
  by_cases h' : (x, q) = (y, p - 1)
  · obtain ⟨rfl, hq⟩ := Prod.mk.inj h'
    have hp : (F.obj (.toDual x)).d p (p - 1) a = 0 :=
      congr($((F.obj (.toDual x)).shape p (p - 1) fun e => h (Prod.ext rfl (by
        have : p - 1 + 1 = p := e
        exact (congrArg (· + 1) hq).trans this))) a)
    rw [hp, DFinsupp.single_zero, DFinsupp.zero_apply]
  · exact DFinsupp.single_eq_of_ne h'

variable (F) in
/-- The projection to the value at the cuts `S`. -/
def projectionAt (S : Cuts C) : (localPart F S.1).complex ⟶ F.obj (.toDual S) where
  f n := ModuleCat.ofHom ((DFinsupp.lapply (S, n) : Total F →ₗ[K] Value F (S, n)) ∘ₗ
    atEmpty F S.1 ∘ₗ (localPart F S.1).val n)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    refine (inner_apply _ S j).symm.trans ?_
    refine congrArg (fun w : Total F => w (S, j)) ?_
    exact ((congrArg (atEmpty F S.1) ((localPart F S.1).val_d v)).trans
      (atEmpty_diff ((localPart F S.1).val_mem v))).symm

variable (F) in
/-- The complexes of chains on blob diagrams with given cuts outside the blobs. -/
def localDiagram : (Cuts C)ᵒᵈ →o Subcomplex (diff F) where
  toFun S := localPart F S.ofDual.1
  monotone' _ _ h _ := localChains_mono h

theorem glue_compl_apply {S S' : Cuts C} (h : S'.1 ⊆ S.1) {w : Total F}
    (hw : w ∈ supportedOn F fun i => i.1.1 = S.1 ∧ i.2 = n) :
    glue (S'.1 : Set C)ᶜ w (S', n) = forget h n (w (S, n)) := by
  refine map_eq_of_mem_supportedOn (f := DFinsupp.lapply (S', n) ∘ₗ glue (S'.1 : Set C)ᶜ)
    (g := forget h n ∘ₗ DFinsupp.lapply (S, n)) (fun ⟨x, q⟩ hi a => ?_) hw
  obtain ⟨hx, rfl⟩ := hi
  obtain rfl : x = S := Subtype.ext hx
  have hS' : outside (S'.1 : Set C)ᶜ x.1 = S'.1 := by
    ext t
    simp only [mem_outside, Set.mem_compl_iff, not_not, Finset.mem_coe]
    exact ⟨fun h => h.2, fun ht => ⟨h ht, ht⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, glue_single (hS'.symm ▸ S'.2),
    single_forget_congr (y' := S') hS' _ h, DFinsupp.lapply_apply, DFinsupp.lapply_apply,
    DFinsupp.single_eq_same, DFinsupp.single_eq_same]

variable (F) in
/-- The **projection** to the diagram. -/
def projection : Subcomplex.functor (localDiagram F) ⟶ F where
  app S := projectionAt F S.ofDual
  naturality S S' f := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    refine .trans ?_ (glue_compl_apply f.le (atEmpty_mem (Subcomplex.val_mem _ v)))
    exact congrArg (fun w : Total F => w (S'.ofDual, n))
      (glue_of_subset (Set.compl_subset_compl.2 (Finset.coe_subset.2 f.le)) _).symm

/-- Chains of degree zero are cycles. -/
theorem diff_eq_zero (hz : z ∈ localChains F S 0) : diff F z = 0 := by
  refine (Submodule.mem_bot K).1 (map_mem_of_mem_chainsOn
    (fun E _ x hx => (Submodule.mem_bot K).2 ?_) hz)
  obtain ⟨hx, -⟩ := mem_coefficients.1 hx
  rw [diff_apply, mapSets_id_single, mapSets_id_single, setDiff_single]
  obtain rfl | hE := E.eq_empty_or_nonempty
  · have h : inner x = 0 := eq_zero_of_mem_supportedOn (p := fun _ => False) (fun _ => id)
      (inner_mem_supportedOn (fun _ _ h => absurd h.1 (by simp)) hx)
    simp [h]
  · have h : x = 0 := eq_zero_of_mem_supportedOn (fun i hi => by
      have := hi.1
      have := Finset.card_pos.2 hE
      omega) hx
    simp [h]

variable (F) in
/-- The kernel of the projection to the value at the cuts `S`. -/
def kernelPart (S : Finset C) : Subcomplex (diff F) where
  part n := localChains F S n ⊓ LinearMap.ker (atEmpty F S)
  map_part hz := ⟨diff_mem_localChains hz.1, LinearMap.mem_ker.2 (by
    rw [atEmpty_diff hz.1, LinearMap.mem_ker.1 hz.2, map_zero])⟩
  map_map _ := diff_diff _

variable (F) in
/-- The kernels of the projections. -/
def kernelDiagram : (Cuts C)ᵒᵈ →o Subcomplex (diff F) where
  toFun S := kernelPart F S.ofDual.1
  monotone' S S' h _ z hz := ⟨localChains_mono h hz.1, LinearMap.mem_ker.2
    ((glue_of_subset (V := (S.ofDual.1 : Set C)ᶜ) (U := (S'.ofDual.1 : Set C)ᶜ)
      (Set.compl_subset_compl.2 (Finset.coe_subset.2 h)) (z ∅)).symm.trans
        ((congrArg (glue _) (LinearMap.mem_ker.1 hz.2)).trans (map_zero _)))⟩

variable (F) in
/-- The inclusion of the kernels. -/
def kernelInclusion :
    Subcomplex.functor (kernelDiagram F) ⟶ Subcomplex.functor (localDiagram F) where
  app _ := Subcomplex.incl fun _ => inf_le_left
  naturality _ _ _ := rfl

end FurtherNotions.LocalHocolim

end
