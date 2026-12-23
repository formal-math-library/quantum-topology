/-
Checked moves of the run of the last companion polygon, file 10.
-/
import Canon.Lemmas.Knot.CompanionChain.FinishStates3

/-!
# Checked moves of the run of the last companion polygon, file 10

## Main results

* `Knot.CompanionChain.finish_run19`:
  checked steps join the states.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 19 of the run of the last companion polygon. -/
def finishSteps19 : List Step :=
  [.insert 0 1 (vertex (-43019625) 100012250 (-71379164672750)),
   .insert 0 2 (vertex (-43019666) 100013501 (-71379164672835)),
   .insert 0 1 (vertex (-43019628) 100013557 (-71379164672929)),
   .insert 0 1 (vertex (-43019589) 100013616 (-71379164673026)),
   .insert 0 1 (vertex (-43019553) 100013670 (-71379164673116)),
   .insert 0 1 (vertex (-43019518) 100013723 (-71379164673205)),
   .insert 0 1 (vertex (-43019482) 100013777 (-71379164673295)),
   .insert 0 1 (vertex (-43019375) 100013938 (-71379164673563)),
   .insert 0 1 (vertex (-43019291) 100014062 (-71379164673771)),
   .insert 0 1 (vertex (-43018821) 100014768 (-71379164674947)),
   .insert 0 1 (vertex (-43018513) 100015232 (-71379164675719)),
   .insert 0 1 (vertex (-43018061) 100015909 (-71379164676848)),
   .insert 0 1 (vertex (-43018037) 100015945 (-71379164676908)),
   .insert 0 2 (vertex (-43018270) 100016539 (-71379164676730)),
   .insert 0 1 (vertex (-43018276) 100016551 (-71379164676724)),
   .insert 0 1 (vertex (-43018283) 100016565 (-71379164676717)),
   .insert 0 1 (vertex (-43018289) 100016577 (-71379164676711)),
   .insert 0 1 (vertex (-43018393) 100016786 (-71379164676607)),
   .insert 0 1 (vertex (-43018465) 100016928 (-71379164676535)),
   .insert 0 2 (vertex (-43018389) 100016982 (-71379164675797)),
   .insert 0 1 (vertex (-43018313) 100016856 (-71379164675771)),
   .insert 0 1 (vertex (-43018208) 100016681 (-71379164675736)),
   .insert 0 1 (vertex (-43018192) 100016653 (-71379164675730)),
   .insert 0 1 (vertex (-43018175) 100016625 (-71379164675725)),
   .insert 0 1 (vertex (-43018159) 100016597 (-71379164675719)),
   .insert 0 1 (vertex (-43017819) 100016031 (-71379164675607)),
   .insert 0 1 (vertex (-43017665) 100015775 (-71379164675555)),
   .insert 0 1 (vertex (-43017464) 100015439 (-71379164675488)),
   .insert 0 1 (vertex (-43017406) 100015343 (-71379164675468)),
   .insert 0 1 (vertex (-43017329) 100015214 (-71379164675443)),
   .insert 0 1 (vertex (-43017311) 100015186 (-71379164675437)),
   .insert 0 1 (vertex (-43017295) 100015157 (-71379164675432)),
   .insert 0 1 (vertex (-43017277) 100015129 (-71379164675426)),
   .insert 0 1 (vertex (-43017187) 100014978 (-71379164675396)),
   .insert 0 1 (vertex (-43017121) 100014868 (-71379164675374)),
   .insert 0 3 (vertex (-43017844) 100012688 (-71379164671156)),
   .insert 0 1 (vertex (-43017906) 100012812 (-71379164671094)),
   .insert 0 2 (vertex (-43018150) 100013000 (-71379164671750)),
   .insert 0 1 (vertex (-43018250) 100013000 (-71379164672250)),
   .insert 0 2 (vertex (-43018828) 100013344 (-71379164675828)),
   .insert 0 1 (vertex (-43018808) 100013384 (-71379164675808)),
   .insert 0 1 (vertex (-43018788) 100013424 (-71379164675788)),
   .insert 0 1 (vertex (-43018768) 100013464 (-71379164675768)),
   .insert 0 1 (vertex (-43018542) 100013917 (-71379164675542)),
   .insert 0 1 (vertex (-43018458) 100014083 (-71379164675458)),
   .insert 0 1 (vertex (-43018375) 100014250 (-71379164675375)),
   .insert 0 1 (vertex (-43018291) 100014416 (-71379164675291))]

/-- The moves of part 19 are checked. -/
theorem finish_run19 :
    run finishSteps19 finish18 =
      some finish19 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
