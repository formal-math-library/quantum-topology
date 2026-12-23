import Canon.Bordism.Higher.Gamma

/-!
# The union of a tuple of bordisms

In a tuple of disjoint bordisms some of the entries are an open part of the union of all of them.
-/

open HigherBord

namespace Published2.IndexFiltration

variable {n d l m : ℕ} {K : Fin d → ℕ}

/-- The inclusion into `ℝ^∞ × ℝ^d × |Δ^l|_e` is continuous. -/
theorem continuous_toInf {r : ℕ} : Continuous (Total.toInf (r := r) (d := d) (l := l)) := by
  refine (continuous_pi fun i => ?_).prodMk continuous_snd
  unfold extendZero
  split_ifs <;> fun_prop

/-- Some of the bordisms of a tuple are an open part of the union of all. -/
theorem exists_isOpen_iUnion_inter (p : StablePBordTuple n d m K l) (S : Set (Fin m)) :
    ∃ O : Set (TotalInf d l), IsOpen O ∧ ⋃ β ∈ S, p.1.2 β = (⋃ β, p.1.2 β) ∩ O := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  choose σ hσI hσM using h
  have hσ : Pairwise (Function.onFun Disjoint fun β => (σ β).M) := fun β γ hβγ =>
    Disjoint.of_image (f := Total.toInf) (by rw [hσM, hσM]; exact hdisj hβγ)
  let t (x : TotalInf d l) : Total r d l := (fun i => x.1 i, x.2)
  have ht : Continuous t := by fun_prop
  have htx (x : Total r d l) : t x.toInf = x :=
    Prod.ext (funext fun i => by simp [t, Total.toInf, extendZero]) rfl
  refine ⟨(closure (⋃ β ∈ Sᶜ, p.1.2 β))ᶜ, isClosed_closure.isOpen_compl, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨β, hβ, hx⟩ := Set.mem_iUnion₂.1 hx
    refine ⟨Set.mem_iUnion.2 ⟨β, hx⟩, fun hx' => ?_⟩
    rw [← hσM] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine PBordSimplex.notMem_closure_iUnion_ne p.1.1 σ hσI hσ β y hy ?_
    rw [← htx y]
    refine map_mem_closure ht hx' fun z hz => ?_
    obtain ⟨γ, hγ, hzγ⟩ := Set.mem_iUnion₂.1 hz
    rw [← hσM] at hzγ
    obtain ⟨z, hz', rfl⟩ := hzγ
    rw [htx]
    exact Set.mem_iUnion.2 ⟨⟨γ, fun h => hγ (h ▸ hβ)⟩, hz'⟩
  · rintro ⟨hx, hxO⟩
    obtain ⟨β, hx⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion₂.2 ⟨β, by_contra fun hβ => hxO (subset_closure ?_), hx⟩
    exact Set.mem_iUnion₂.2 ⟨β, hβ, hx⟩

end Published2.IndexFiltration
