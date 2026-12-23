import Canon.Lemmas.PDG.Box.Functor
import Canon.Lemmas.PDG.Homotopy
import Canon.Lemmas.PDG.TensorHomotopy
import Canon.Published3.PDG.BimoduleHom
import Canon.Published3.PDG.BimoduleTensor

/-!
# The functors of a p-DG bimodule and homotopies

The hom functor and the tensor functor of a p-DG bimodule take null-homotopic maps to null-homotopic
ones.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct Finset

namespace Published3.PDG.Bimodule

universe u

section Hom

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}
  (X : Bimodule A B) {M N : PDG.Mod A}

/-- The iterated commutators of the composition with a map are the compositions with those of the
map. -/
theorem iterate_homComp {i : ℤ} {h : M.carrier →ₗ[A.carrier] N.carrier}
    (hh : h ∈ mapsOfDegree M N i) (j : ℕ) (f : (X.hom M).carrier) (x : X.carrier) :
    (((fun g : (X.hom M).carrier →ₗ[k] (X.hom N).carrier =>
      (X.hom N).d.comp g - g.comp (X.hom M).d)^[j] ((X.homComp hh).restrictScalars k)) f).1 x =
    ((fun g : M.carrier →ₗ[k] N.carrier => N.d.comp g - g.comp M.d)^[j] (h.restrictScalars k))
      (f.1 x) := by
  induction j generalizing f x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set H := (fun g : (X.hom M).carrier →ₗ[k] (X.hom N).carrier =>
      (X.hom N).d.comp g - g.comp (X.hom M).d)^[j] ((X.homComp hh).restrictScalars k)
    set h' := (fun g : M.carrier →ₗ[k] N.carrier => N.d.comp g - g.comp M.d)^[j]
      (h.restrictScalars k)
    have h₁ : (H ((X.hom M).d f)).1 x = h' (M.d (f.1 x)) - h' (f.1 (X.d x)) :=
      (ih ((X.hom M).d f) x).trans (map_sub h' _ _)
    show (N.d ((H f).1 x) - (H f).1 (X.d x)) - (H ((X.hom M).d f)).1 x =
      N.d (h' (f.1 x)) - h' (M.d (f.1 x))
    rw [h₁, ih, ih]
    abel

/-- The sum of a null-homotopy is an iterated commutator. -/
theorem sum_eq_iterate {C : PDG.Alg k p δ} {M N : PDG.Mod C} (h : M.carrier →ₗ[k] N.carrier)
    (m : M.carrier) : ∑ i ∈ range p, (N.d ^ i) (h ((M.d ^ (p - 1 - i)) m)) =
      ((fun g : M.carrier →ₗ[k] N.carrier => N.d.comp g - g.comp M.d)^[p - 1] h) m := by
  rw [← PComplex.sum_homotopy_eq_iterate M.d N.d Fact.out (CharP.cast_eq_zero k p) h,
    LinearMap.sum_apply, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp [show p - 1 - (p - 1 - i) = i by omega]

/-- The composition with a null-homotopic map is null-homotopic. -/
theorem isNullHomotopic_homComp {g : M.carrier →ₗ[A.carrier] N.carrier} {i : ℤ}
    (hg : g ∈ mapsOfDegree M N i) (hg' : PDG.IsNullHomotopic A.carrier (M := M) (N := N) g) :
    PDG.IsNullHomotopic B.carrier (M := X.hom M) (N := X.hom N) (X.homComp hg) := by
  obtain ⟨h, hh, hh'⟩ := hg'
  have hh₀ : h ∈ mapsOfDegree M N (-(((p : ℤ) - 1) * δ)) := fun j m hm =>
    (sub_eq_add_neg j _) ▸ hh j m hm
  refine ⟨X.homComp hh₀, fun j f hf => ?_, fun f => Subtype.ext <| LinearMap.ext fun x => ?_⟩
  · rw [sub_eq_add_neg]
    exact X.comp_mem hh₀ hf
  · refine ((hh' (f.1 x)).trans (sum_eq_iterate (h.restrictScalars k) (f.1 x))).trans ?_
    rw [← X.iterate_homComp hh₀]
    exact congrArg (fun F : (X.hom N).carrier => F.1 x)
      (sum_eq_iterate ((X.homComp hh₀).restrictScalars k) f).symm

/-- The hom functor respects homotopies. -/
theorem homotopic_homFunctor {f g : M ⟶ N} (h : PDG.homotopic A f g) :
    PDG.homotopic B (X.homFunctor.map f) (X.homFunctor.map g) := by
  refine PDG.IsNullHomotopic.congr (X.isNullHomotopic_homComp (i := 0)
    (g := f.toLinearMap - g.toLinearMap) (fun j m hm => ?_) h) fun φ => rfl
  rw [add_zero]
  exact sub_mem (f.map_mem j m hm) (g.map_mem j m hm)

end Hom

section Tensor

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}
  (X : Bimodule A B) {N N' : PDG.Mod B}

/-- The tensor product with a null-homotopic map is null-homotopic. -/
theorem isNullHomotopic_tensorMap {g : N.carrier →ₗ[B.carrier] N'.carrier}
    (hg : PDG.IsNullHomotopic B.carrier (M := N) (N := N') g) :
    PDG.IsNullHomotopic A.carrier (M := X.tensor N) (N := X.tensor N') (X.tensorMap g) := by
  obtain ⟨h, hdeg, hh⟩ := hg
  refine ⟨X.tensorMap h, fun i m hm => ?_, fun m => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hm
    have hx' := PDG.Mod.map_mem_tensorGrading (M := X.toMod) (M' := X.toMod) (N := N) (N' := N')
      (f := LinearMap.id) (g := h.restrictScalars k) (s := 0) (t := -(((p : ℤ) - 1) * δ))
      (fun j y hy => (add_zero j).symm ▸ hy) (fun j n hn => (hdeg j n hn :)) hx
    rw [zero_add] at hx'
    exact ⟨_, hx', rfl⟩
  obtain ⟨t, rfl⟩ := (X.relations N).mkQ_surjective m
  have hS : g.restrictScalars k = ∑ i ∈ Finset.range p,
      (N'.d ^ (p - 1 - i)).comp ((h.restrictScalars k).comp (N.d ^ i)) := by
    refine LinearMap.ext fun n => (hh n).trans ?_
    rw [LinearMap.sum_apply, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
    rfl
  have key := congrArg (fun T => (X.relations N').mkQ (T t))
    ((congrArg (LinearMap.lTensor X.carrier) hS).trans (PComplex.sum_homotopy_tensor_left N.d N'.d
      X.d Fact.out (CharP.cast_eq_zero k p) (h.restrictScalars k)))
  refine key.trans ?_
  rw [LinearMap.sum_apply, map_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
  exact ((congrArg (fun y => ((X.tensor N').d ^ i) (X.tensorMap h y))
    (PDG.Mod.quotientD_pow_mk (M := Published3.PDG.tensor X.toMod N) (fun _ => d_mem_relations)
      (p - 1 - i) t)).trans
    (PDG.Mod.quotientD_pow_mk (M := Published3.PDG.tensor X.toMod N') (fun _ => d_mem_relations)
      i _)).symm

/-- The tensor functor respects homotopies. -/
theorem homotopic_tensorFunctor {f g : N ⟶ N'} (h : PDG.homotopic B f g) :
    PDG.homotopic A (X.tensorFunctor.map f) (X.tensorFunctor.map g) := by
  refine PDG.IsNullHomotopic.congr (X.isNullHomotopic_tensorMap
    (g := f.toLinearMap - g.toLinearMap) h) fun m => ?_
  obtain ⟨t, rfl⟩ := (X.relations N).mkQ_surjective m
  refine (congrArg (X.relations N').mkQ (LinearMap.congr_fun
    (LinearMap.lTensor_sub (M := X.carrier) (f.toLinearMap.restrictScalars k)
      (g.toLinearMap.restrictScalars k)) t)).trans ?_
  exact map_sub (X.relations N').mkQ _ _

end Tensor

end Published3.PDG.Bimodule
